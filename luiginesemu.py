#!/usr/bin/env python3
"""luiginesemu0.11.x — single-file NES/Famicom emulator
(full 2A03 opcode set, 200+ mappers, FDS, NTSC/PAL/Dendy, NES/Famicom, 60 fps)

Runs on Windows, macOS, Linux and the BSDs with stock Python 3.9 or newer.

Boot-hardened: mapper fallback, reset-vector validation, warm framebuffer,
`--headless --frames N` self-test.
"""
from __future__ import annotations

import copy
import ctypes
import ctypes.util
import math
import os
import pickle
import sys
import threading
import time
import zipfile
import zlib
from array import array
from collections import deque

try:
    import tkinter as tk
    from tkinter import filedialog, messagebox
except ImportError:             # headless mode works without Tk
    tk = filedialog = messagebox = None

# =============================================================================
#  PALETTE - 64 NES colors (RGB), untinted 2C02
# =============================================================================

_NES_PAL = (
    (0x66,0x66,0x66),(0x00,0x2A,0x88),(0x14,0x12,0xA7),(0x3B,0x00,0xA4),
    (0x5C,0x00,0x7E),(0x6E,0x00,0x40),(0x6C,0x06,0x00),(0x56,0x1D,0x00),
    (0x33,0x35,0x00),(0x0B,0x48,0x00),(0x00,0x52,0x00),(0x00,0x4F,0x08),
    (0x00,0x40,0x4D),(0x00,0x00,0x00),(0x00,0x00,0x00),(0x00,0x00,0x00),
    (0xAD,0xAD,0xAD),(0x15,0x5F,0xD9),(0x42,0x40,0xFF),(0x75,0x27,0xFE),
    (0xA0,0x1A,0xCC),(0xB7,0x1E,0x7B),(0xB5,0x31,0x20),(0x99,0x4E,0x00),
    (0x6B,0x6D,0x00),(0x38,0x87,0x00),(0x0C,0x93,0x00),(0x00,0x8F,0x32),
    (0x00,0x7C,0x8D),(0x00,0x00,0x00),(0x00,0x00,0x00),(0x00,0x00,0x00),
    (0xFF,0xFE,0xFF),(0x64,0xB0,0xFF),(0x92,0x90,0xFF),(0xC6,0x76,0xFF),
    (0xF3,0x6A,0xFF),(0xFE,0x6E,0xCC),(0xFE,0x81,0x70),(0xEA,0x9E,0x22),
    (0xBC,0xBE,0x00),(0x88,0xD8,0x00),(0x5C,0xE4,0x30),(0x45,0xE0,0x82),
    (0x48,0xCD,0xDE),(0x4F,0x4F,0x4F),(0x00,0x00,0x00),(0x00,0x00,0x00),
    (0xFF,0xFE,0xFF),(0xC0,0xDF,0xFF),(0xD3,0xD2,0xFF),(0xE8,0xC8,0xFF),
    (0xFB,0xC2,0xFF),(0xFE,0xC4,0xEA),(0xFE,0xCC,0xC5),(0xF7,0xD8,0xA5),
    (0xE4,0xE5,0x94),(0xCF,0xEF,0x96),(0xBD,0xF4,0xAB),(0xB3,0xF3,0xCC),
    (0xB5,0xEB,0xF2),(0xB8,0xB8,0xB8),(0x00,0x00,0x00),(0x00,0x00,0x00),
)


NES_PALETTE_RGB = tuple(_NES_PAL)
NES_PALETTE_HEX = tuple("#%02x%02x%02x" % c for c in NES_PALETTE_RGB)
NES_PALETTE_BYTES = tuple(bytes(c) for c in NES_PALETTE_RGB)
_PAL_FLAT = b"".join(NES_PALETTE_BYTES)


def _emphasis_palette(mask):
    """$2001 emphasis bits 5-7 darken the complementary colour guns."""
    out = []
    for r, g, b in NES_PALETTE_RGB:
        if mask & 1:
            g *= 0.80
            b *= 0.80
        if mask & 2:
            r *= 0.80
            b *= 0.80
        if mask & 4:
            r *= 0.80
            g *= 0.80
        out.append((int(r), int(g), int(b)))
    return out


# Indexed by the three emphasis bits so the blitter stays a single lookup.
_PAL_FLAT_EMPH = tuple(b"".join(bytes(c) for c in _emphasis_palette(m))
                       for m in range(8))


def _channel_tables(flat):
    """Three 256-byte translate tables (R, G, B) for one emphasis palette."""
    out = []
    for ch in range(3):
        t = bytearray(256)
        for i in range(256):
            t[i] = flat[(i & 0x3F) * 3 + ch]
        out.append(bytes(t))
    return tuple(out)


_PAL_RGB_TABLES = tuple(_channel_tables(f) for f in _PAL_FLAT_EMPH)


# =============================================================================
#  Region timing
# =============================================================================

class Timing:
    """Per-region 2A03/2C02 parameters.

    ppu_per_cpu   PPU dots per CPU cycle (3 on NTSC/Dendy, 3.2 on PAL)
    vblank_line   scanline that raises the vblank flag / NMI
                  (241 on NTSC and PAL, 291 on Dendy after 51 idle lines)
    apu_pal       APU uses the PAL noise/DMC/frame-counter tables
                  (the Dendy's UA6527P is an NTSC-table 2A03 clone)
    emph_swap     red/green emphasis bits are swapped (PAL 2C07, Dendy)
    odd_skip      pre-render line drops a dot on odd frames (NTSC only)
    """
    __slots__ = ("name", "scanlines", "dots", "fps", "cpu_hz", "ppu_per_cpu",
                 "vblank_line", "apu_pal", "emph_swap", "odd_skip")

    def __init__(self, name, scanlines, dots, fps, cpu_hz, ppu_per_cpu=3.0,
                 vblank_line=241, apu_pal=False, emph_swap=False,
                 odd_skip=False):
        self.name = name
        self.scanlines = scanlines
        self.dots = dots
        self.fps = fps
        self.cpu_hz = cpu_hz
        self.ppu_per_cpu = ppu_per_cpu
        self.vblank_line = vblank_line
        self.apu_pal = apu_pal
        self.emph_swap = emph_swap
        self.odd_skip = odd_skip

    @property
    def cycles_per_scanline(self):
        # Exactly 341 dots: 113.667 CPU cycles NTSC/Dendy, 106.5625 PAL.
        return self.dots / self.ppu_per_cpu

    @property
    def cycles_per_frame(self):
        return self.cycles_per_scanline * self.scanlines


NTSC_TIMING = Timing("NTSC", 262, 341, 60.0988, 1789772.7272,
                     ppu_per_cpu=3.0, vblank_line=241, odd_skip=True)
PAL_TIMING = Timing("PAL", 312, 341, 50.0070, 1662607.125,
                    ppu_per_cpu=3.2, vblank_line=241, apu_pal=True,
                    emph_swap=True)
DENDY_TIMING = Timing("Dendy", 312, 341, 50.0070, 1773447.467,
                      ppu_per_cpu=3.0, vblank_line=291, emph_swap=True)
TIMINGS = {"ntsc": NTSC_TIMING, "pal": PAL_TIMING, "dendy": DENDY_TIMING}

# Display is locked to 60 Hz for NTSC.  PAL/Dendy run at 50 Hz unless the
# "PAL 60" speed-up option is on, in which case every region displays at 60.
DEFAULT_FPS = 60.0

# =============================================================================
#  iNES / NES 2.0 / FDS loader
# =============================================================================

_FDS_BIOS_NAMES = ("disksys.rom", "fdsbios.bin", "DISKSYS.ROM", "disksys.bin",
                   "FDSBIOS.BIN", "disksys.fds")


def _data_dir():
    """Per-user folder for saves whose ROM folder is read-only."""
    home = os.path.expanduser("~")
    if sys.platform == "win32":
        root = os.environ.get("APPDATA") or os.path.join(home, "AppData", "Roaming")
    elif sys.platform == "darwin":
        root = os.path.join(home, "Library", "Application Support")
    else:
        root = os.environ.get("XDG_DATA_HOME") or os.path.join(home, ".local", "share")
    return os.path.join(root, "luiginesemu")


def _side_path(rom_path, ext):
    """Save file next to the ROM, or in _data_dir() if that is not writable."""
    base = os.path.splitext(os.path.abspath(rom_path))[0] + ext
    folder = os.path.dirname(base)
    if os.path.isfile(base) and os.access(base, os.W_OK) \
            and os.access(folder, os.W_OK):
        return base
    if os.access(folder, os.W_OK):
        return base
    alt = _data_dir()
    try:
        os.makedirs(alt, exist_ok=True)
    except OSError:
        return base
    return os.path.join(alt, os.path.basename(base))


def _read_image(path):
    """Raw image bytes and inner file name; .zip archives are opened."""
    with open(path, "rb") as f:
        data = f.read()
    if data[:4] != b"PK\x03\x04":
        return data, path
    with zipfile.ZipFile(path) as z:
        for want in (".nes", ".fds"):
            for info in z.infolist():
                if info.filename.lower().endswith(want):
                    return z.read(info), info.filename
    raise ValueError("No .nes or .fds image inside this archive")


def _find_fds_bios(rom_path=None):
    roots = [os.getcwd(), _data_dir()]
    if rom_path:
        roots.insert(0, os.path.dirname(os.path.abspath(rom_path)))
    try:
        roots.insert(0, os.path.dirname(os.path.abspath(sys.argv[0])))
    except (NameError, OSError):
        pass
    try:
        roots.append(os.path.dirname(os.path.abspath(__file__)))
    except NameError:
        pass
    for root in roots:
        for name in _FDS_BIOS_NAMES:
            path = os.path.join(root, name)
            if os.path.isfile(path):
                return path
    return None


class INESHeader:
    __slots__ = ("prg_banks", "chr_banks", "mapper", "mirroring", "battery",
                 "trainer", "four_screen", "is_nes2", "submapper", "prg_ram",
                 "prg_nvram", "chr_ram", "tv_system", "filename", "title")

    def __init__(self, data, filename=""):
        if len(data) < 16 or data[0:4] != b"NES\x1a":
            raise ValueError("Not a valid iNES file (missing NES<EOF> magic)")
        self.filename = filename
        self.title = os.path.basename(filename) if filename else "untitled"
        self.prg_banks = data[4]
        self.chr_banks = data[5]
        f6, f7 = data[6], data[7]
        self.mirroring = "vertical" if (f6 & 1) else "horizontal"
        self.battery = bool(f6 & 2)
        self.trainer = bool(f6 & 4)
        self.four_screen = bool(f6 & 8)
        self.is_nes2 = ((f7 >> 2) & 3) == 2
        self.prg_nvram = 0
        self.chr_ram = 0
        if self.is_nes2:
            self.mapper = (f6 >> 4) | (f7 & 0xF0) | ((data[8] & 0x0F) << 8)
            self.submapper = data[8] >> 4
            prg_hi = data[9] & 0x0F
            chr_hi = data[9] >> 4
            if prg_hi == 0xF:
                size = (1 << (data[4] >> 2)) * ((data[4] & 3) * 2 + 1)
                self.prg_banks = max(1, (size + 16383) // 16384)
            else:
                self.prg_banks |= prg_hi << 8
            if chr_hi == 0xF:
                size = (1 << (data[5] >> 2)) * ((data[5] & 3) * 2 + 1)
                self.chr_banks = size // 8192
            else:
                self.chr_banks |= chr_hi << 8
            lo, hi = data[10] & 0x0F, data[10] >> 4
            self.prg_ram = (64 << lo) if lo else 0
            self.prg_nvram = (64 << hi) if hi else 0
            lo, hi = data[11] & 0x0F, data[11] >> 4
            self.chr_ram = ((64 << lo) if lo else 0) + ((64 << hi) if hi else 0)
            tv = data[12] & 3
            self.tv_system = "PAL" if tv == 1 else "Dendy" if tv == 3 else "NTSC"
        else:
            # "DiskDude!" and friends: old tools scribbled over bytes 7-15.
            junk = any(data[12:16])
            if junk:
                f7 = 0
            if self.prg_banks == 0:
                self.prg_banks = 256
            self.mapper = (f6 >> 4) | (f7 & 0xF0)
            self.submapper = 0
            self.prg_ram = data[8] * 8192 if (data[8] and not junk) else 8192
            self.tv_system = "PAL" if (data[9] & 1 and not junk) else "NTSC"


class ROM:
    def __init__(self, path):
        data, inner = _read_image(path)
        self.fds = None
        if inner.lower().endswith(".fds") and data[:4] != b"NES\x1a":
            self._init_fds(data, path)
            return
        if data[:4] == b"FDS\x1a" or path.lower().endswith(".fds"):
            self._init_fds(data, path)
            return
        self.header = h = INESHeader(data, path)
        off = 16
        if h.trainer:
            self.trainer = data[off:off + 512]
            off += 512
        else:
            self.trainer = b""
        prg_size = h.prg_banks * 16384
        chr_size = h.chr_banks * 8192
        if prg_size == 0:
            raise ValueError("ROM declares no PRG data")
        self.crc = zlib.crc32(data[off:]) & 0xFFFFFFFF
        self.prg = bytearray(data[off:off + prg_size])
        if chr_size == 0 and 0 < len(self.prg) < prg_size \
                and prg_size % len(self.prg) == 0:
            # Over-dumped header or an 8K NROM: mirror the data that exists.
            self.prg *= prg_size // len(self.prg)
        if len(self.prg) < prg_size:
            self.prg.extend(bytes(prg_size - len(self.prg)))
        if len(self.prg) % 8192:
            self.prg.extend(bytes(8192 - len(self.prg) % 8192))
        off += prg_size
        if chr_size > 0:
            self.chr = bytearray(data[off:off + chr_size])
            if len(self.chr) < chr_size:
                self.chr.extend(bytes(chr_size - len(self.chr)))
            self.has_chr_ram = False
        else:
            self.chr = bytearray(max(8192, h.chr_ram))
            self.has_chr_ram = True

    def _init_fds(self, data, path):
        bios_path = _find_fds_bios(path)
        if bios_path is None:
            raise ValueError(
                "Famicom Disk System image needs the BIOS (disksys.rom) "
                "next to the image or in " + _data_dir())
        with open(bios_path, "rb") as f:
            bios = f.read()
        if len(bios) < 8192:
            raise ValueError("disksys.rom is too short")
        hdr = bytearray(b"NES\x1a" + bytes(12))
        hdr[4] = 2          # 32K PRG: 8K BIOS window + 24K scratch
        hdr[5] = 0          # CHR-RAM
        hdr[6] = 0x42       # mapper low nibble 4, battery
        hdr[7] = 0x10       # mapper high nibble 1 -> mapper 20
        self.header = h = INESHeader(bytes(hdr), path)
        self.trainer = b""
        self.crc = zlib.crc32(data) & 0xFFFFFFFF
        self.prg = bytearray(bios[-8192:]) + bytearray(24576)
        self.chr = bytearray(8192)
        self.has_chr_ram = True
        self.fds = bytearray(data[16:] if data[:4] == b"FDS\x1a" else data)


# =============================================================================
#  Mappers - shared 8K-PRG / 1K-CHR / 1K-nametable banking core
# =============================================================================

_MIRROR4 = ("vertical", "horizontal", "one-screen-lo", "one-screen-hi")


class Mapper:
    needs_cpu_clock = False
    has_audio = False
    split_chr = False
    exram_mode = 0
    fallback_from = None
    plain_prg = True        # $8000-$FFFF reads have no side effects
    nt_fetch = None         # hook for boards that watch nametable fetches
    prg6 = None             # PRG-ROM offset mapped at $6000, if any
    chr_ram_base = 1 << 30  # CHR offsets from here on are writable RAM
    chr_ram1 = 0

    def __init__(self, rom):
        h = rom.header
        self.rom = rom
        self.header = h
        self.prg = rom.prg
        self.chr = rom.chr
        self.chr_writable = rom.has_chr_ram
        ram = max(8192, (h.prg_ram or 0) + (h.prg_nvram or 0))
        ram = (ram + 8191) & ~8191
        self.prg_ram = bytearray(ram)
        self.prg_ram_enabled = True
        self.prg_ram_writable = True
        self.irq_pending = False
        self.cpu = None
        self.prg_count8 = max(1, len(self.prg) >> 13)
        self.chr_count1 = max(1, len(self.chr) >> 10)
        self.irq_never = 1 << 30
        self.prg_map = [0, 0, 0, 0]
        self.prg_banks8 = [bytes(self.prg[i << 13:(i + 1) << 13])
                           for i in range(self.prg_count8)]
        self.prg_pages = [self.prg_banks8[0]] * 4
        self.chr_map = [0] * 8
        self.chr_vers = [0] * (self.chr_count1 + 512)
        self.plain_chr = type(self).ppu_read is Mapper.ppu_read
        self.ciram = bytearray(4096)
        view = memoryview(self.ciram)
        self._ci = tuple(view[i * 1024:(i + 1) * 1024] for i in range(4))
        self.four_screen = h.four_screen
        self._mirroring = ""
        self.nt = [self._ci[0], self._ci[0], self._ci[1], self._ci[1]]
        if self.four_screen:
            self.nt = list(self._ci)
            self._mirroring = "four-screen"
        else:
            self.mirroring = h.mirroring
        self.set_prg32(0)
        self.set_chr8(0)
        if rom.trainer:
            self.prg_ram[0x1000:0x1200] = rom.trainer

    # -- nametable mapping ---------------------------------------------------
    @property
    def mirroring(self):
        return self._mirroring

    @mirroring.setter
    def mirroring(self, mode):
        if self.four_screen:
            return
        ci = self._ci
        if mode == "mapped":
            self.nt = [ci[i] for i in self.nt_sel]
        elif mode == "horizontal":
            self.nt = [ci[0], ci[0], ci[1], ci[1]]
        elif mode == "vertical":
            self.nt = [ci[0], ci[1], ci[0], ci[1]]
        elif mode == "one-screen-lo":
            self.nt = [ci[0]] * 4
        elif mode == "one-screen-hi":
            self.nt = [ci[1]] * 4
        else:
            return
        self._mirroring = mode

    def mirror4(self, v):
        self.mirroring = _MIRROR4[v & 3]

    def mirror_vh(self, horizontal):
        self.mirroring = "horizontal" if horizontal else "vertical"

    def set_nt(self, *pages):
        """Arbitrary CIRAM page for each of the four nametables."""
        self.nt_sel = pages
        self.mirroring = "mapped"

    def chr_page_copy(self, bank):
        off = (bank % self.chr_count1) << 10
        return bytearray(self.chr[off:off + 1024])

    def _grow_chr_vers(self):
        need = (len(self.chr) >> 10) + 1
        if len(self.chr_vers) < need:
            self.chr_vers.extend([0] * (need - len(self.chr_vers)))

    def ensure_chr_ram(self, size):
        if self.rom.has_chr_ram and len(self.chr) < size:
            self.chr.extend(bytes(size - len(self.chr)))
        if self.rom.has_chr_ram:
            self.chr_count1 = len(self.chr) >> 10
        self._grow_chr_vers()

    def add_chr_ram(self, size):
        """Append CHR-RAM behind the CHR-ROM for boards that mix both."""
        self.chr_ram_base = len(self.rom.chr)
        self.chr = bytearray(self.rom.chr) + bytearray(size)
        self.chr_ram1 = size >> 10
        self._grow_chr_vers()

    def set_chr_ram1(self, slot, bank):
        if not self.chr_ram1:
            self.set_chr1(slot, bank)
            return
        self.chr_map[slot] = self.chr_ram_base + ((bank % self.chr_ram1) << 10)

    # -- banking helpers (negative bank = counted from the end) ---------------
    def set_prg8(self, slot, bank):
        bank %= self.prg_count8
        self.prg_map[slot] = bank << 13
        self.prg_pages[slot] = self.prg_banks8[bank]

    def set_prg6(self, bank):
        """Map an 8K PRG-ROM bank at $6000."""
        self.prg6 = (bank % self.prg_count8) << 13

    def set_prg16(self, slot, bank):
        b = bank * 2
        self.set_prg8(slot * 2, b)
        self.set_prg8(slot * 2 + 1, b + 1)

    def set_prg16x2(self, bank):
        self.set_prg16(0, bank)
        self.set_prg16(1, bank)

    def set_prg32(self, bank):
        b = bank * 4
        for i in range(4):
            self.set_prg8(i, b + i)

    def set_chr1(self, slot, bank):
        self.chr_map[slot] = (bank % self.chr_count1) << 10

    def set_chr2(self, slot, bank):
        self.set_chr1(slot * 2, bank * 2)
        self.set_chr1(slot * 2 + 1, bank * 2 + 1)

    def set_chr4(self, slot, bank):
        for i in range(4):
            self.set_chr1(slot * 4 + i, bank * 4 + i)

    def set_chr8(self, bank):
        for i in range(8):
            self.set_chr1(i, bank * 8 + i)

    # -- bus -----------------------------------------------------------------
    def cpu_read(self, addr):
        if addr >= 0x8000:
            return self.prg[self.prg_map[(addr >> 13) & 3] | (addr & 0x1FFF)]
        if addr >= 0x6000:
            if self.prg6 is not None:
                return self.prg[self.prg6 | (addr & 0x1FFF)]
            if self.prg_ram_enabled:
                return self.prg_ram[addr & 0x1FFF]
            return addr >> 8
        return self.read_low(addr)

    def ram_page(self):
        """Buffer behind $6000-$7FFF when it is plain work RAM, else None."""
        cls = type(self)
        if (cls.cpu_read is Mapper.cpu_read and cls.cpu_write is Mapper.cpu_write
                and self.prg_ram_enabled and self.prg6 is None):
            return self.prg_ram
        return None

    def cpu_write(self, addr, val):
        if addr >= 0x8000:
            self.write_reg(addr, val)
        elif addr >= 0x6000:
            if self.prg_ram_enabled and self.prg_ram_writable \
                    and self.prg6 is None:
                self.prg_ram[addr & 0x1FFF] = val
        else:
            self.write_low(addr, val)

    def read_low(self, addr):
        return addr >> 8

    def write_low(self, addr, val):
        pass

    def write_reg(self, addr, val):
        pass

    def ppu_read(self, addr):
        return self.chr[self.chr_map[addr >> 10] | (addr & 0x3FF)]

    def ppu_write(self, addr, val):
        a = self.chr_map[addr >> 10] | (addr & 0x3FF)
        if self.chr_writable or a >= self.chr_ram_base:
            if self.chr[a] != val:
                self.chr[a] = val
                self.chr_vers[a >> 10] += 1

    # -- timing hooks ----------------------------------------------------------
    def on_scanline(self, line, rendering):
        if rendering and (line < 240 or line >= 261):
            self.scanline_tick()

    def scanline_tick(self):
        pass

    def line_start(self, line, rendering):
        pass

    def a12_rise(self):
        pass

    def cpu_clock(self, cycles):
        pass

    def next_irq(self):
        """Lower bound on the CPU cycles left before cpu_clock() can raise an
        IRQ.  1 is always safe: the CPU then runs one instruction at a time."""
        return 1

    def button_reset(self):
        """Console reset button, for boards that wire it to their latches."""

    def set_fetch(self, phase, large):
        pass

    def audio_clock(self, cycles):
        pass

    def audio_output(self):
        return 0.0

    # -- battery -----------------------------------------------------------------
    def battery_data(self):
        return bytes(self.prg_ram)

    def load_battery(self, data):
        n = min(len(data), len(self.prg_ram))
        self.prg_ram[:n] = data[:n]


class NROM(Mapper):
    pass


class MMC1(Mapper):
    def __init__(self, rom):
        super().__init__(rom)
        h = rom.header
        self.ram_banked = h.is_nes2 and (h.prg_ram + h.prg_nvram) > 8192
        if (not h.is_nes2 and rom.has_chr_ram and h.battery
                and len(self.prg) >= 0x40000):
            # Plain iNES headers cannot declare SOROM / SXROM work RAM.
            self.ram_banked = True
            self.prg_ram = bytearray(32768)
        self.prg_512 = len(self.prg) >= 0x80000
        self.shift = 0x10
        self.control = 0x0C
        self.chr0 = 0
        self.chr1 = 0
        self.prg_bank = 0
        self.last_write = -1
        self.ram_off = 0
        self._update()

    def _update(self):
        c = self.control
        self.mirroring = ("one-screen-lo", "one-screen-hi",
                          "vertical", "horizontal")[c & 3]
        if c & 0x10:
            self.set_chr4(0, self.chr0)
            self.set_chr4(1, self.chr1)
        else:
            self.set_chr4(0, self.chr0 & 0x1E)
            self.set_chr4(1, (self.chr0 & 0x1E) | 1)
        outer = (self.chr0 & 0x10) if self.prg_512 else 0
        bank = self.prg_bank & 0x0F
        mode = (c >> 2) & 3
        if mode < 2:
            self.set_prg16(0, outer | (bank & 0x0E))
            self.set_prg16(1, outer | (bank & 0x0E) | 1)
        elif mode == 2:
            self.set_prg16(0, outer)
            self.set_prg16(1, outer | bank)
        else:
            self.set_prg16(0, outer | bank)
            self.set_prg16(1, outer | 0x0F)
        self.prg_ram_enabled = not (self.prg_bank & 0x10)
        if self.ram_banked:
            self.ram_off = (((self.chr0 >> 2) & 3) << 13) % len(self.prg_ram)

    def cpu_read(self, addr):
        if addr >= 0x8000:
            return self.prg[self.prg_map[(addr >> 13) & 3] | (addr & 0x1FFF)]
        if addr >= 0x6000 and self.prg_ram_enabled:
            return self.prg_ram[self.ram_off | (addr & 0x1FFF)]
        return addr >> 8

    def ram_page(self):
        if self.prg_ram_enabled and not self.ram_off:
            return self.prg_ram
        return None

    def cpu_write(self, addr, val):
        if addr >= 0x8000:
            self.write_reg(addr, val)
        elif addr >= 0x6000 and self.prg_ram_enabled:
            self.prg_ram[self.ram_off | (addr & 0x1FFF)] = val

    def write_reg(self, addr, val):
        # The serial port ignores the second write of a read-modify-write
        # (same cycle in step(), consecutive cycle in run()).
        if self.cpu is not None:
            cyc = self.cpu.cycles
            if self.last_write >= 0 and 0 <= cyc - self.last_write <= 1:
                return
            self.last_write = cyc
        if val & 0x80:
            self.shift = 0x10
            self.control |= 0x0C
            self._update()
            return
        done = self.shift & 1
        self.shift = (self.shift >> 1) | ((val & 1) << 4)
        if done:
            v = self.shift
            self.shift = 0x10
            reg = (addr >> 13) & 3
            if reg == 0:
                self.control = v
            elif reg == 1:
                self.chr0 = v
            elif reg == 2:
                self.chr1 = v
            else:
                self.prg_bank = v
            self._update()


class MMC1A(MMC1):
    """Mapper 155: MMC1A has no work-RAM disable bit."""

    def _update(self):
        super()._update()
        self.prg_ram_enabled = True


class UxROM(Mapper):
    shift = 0

    def __init__(self, rom):
        super().__init__(rom)
        self.set_prg16(0, 0)
        self.set_prg16(1, -1)

    def write_reg(self, addr, val):
        if self.header.is_nes2 and self.header.submapper == 2:
            val &= self.cpu_read(addr)          # AND-type bus conflict
        self.set_prg16(0, val >> self.shift)


class UN1ROM(UxROM):
    shift = 2


class UNROM180(Mapper):
    def __init__(self, rom):
        super().__init__(rom)
        self.set_prg16(0, 0)
        self.set_prg16(1, 0)

    def write_reg(self, addr, val):
        self.set_prg16(1, val)


class CNROM(Mapper):
    def write_reg(self, addr, val):
        if self.header.is_nes2 and self.header.submapper == 2:
            val &= self.cpu_read(addr)          # AND-type bus conflict
        self.set_chr8(val)


class CNROM185(Mapper):
    def __init__(self, rom):
        super().__init__(rom)
        self.chr_on = True

    def write_reg(self, addr, val):
        self.chr_on = bool(val & 3) and val != 0x13

    def ppu_read(self, addr):
        if not self.chr_on:
            return 0xFF
        return self.chr[self.chr_map[addr >> 10] | (addr & 0x3FF)]


class AxROM(Mapper):
    def __init__(self, rom):
        super().__init__(rom)
        self.mirroring = "one-screen-lo"

    def write_reg(self, addr, val):
        self.set_prg32(val & 0x0F)
        self.mirroring = "one-screen-hi" if (val & 0x10) else "one-screen-lo"


class MMC2(Mapper):
    mmc4 = False

    def __init__(self, rom):
        super().__init__(rom)
        self.chr_regs = [0, 0, 0, 0]
        self.latch0 = 1
        self.latch1 = 1
        if self.mmc4:
            self.set_prg16(0, 0)
            self.set_prg16(1, -1)
        else:
            self.set_prg8(0, 0)
            self.set_prg8(1, -3)
            self.set_prg8(2, -2)
            self.set_prg8(3, -1)
        self._update_chr()

    def _update_chr(self):
        self.set_chr4(0, self.chr_regs[self.latch0])
        self.set_chr4(1, self.chr_regs[2 + self.latch1])

    def write_reg(self, addr, val):
        r = addr & 0xF000
        if r == 0xA000:
            if self.mmc4:
                self.set_prg16(0, val & 0x0F)
            else:
                self.set_prg8(0, val & 0x0F)
        elif 0xB000 <= r <= 0xE000:
            self.chr_regs[(r - 0xB000) >> 12] = val & 0x1F
            self._update_chr()
        elif r == 0xF000:
            self.mirror_vh(val & 1)

    def ppu_read(self, addr):
        v = self.chr[self.chr_map[addr >> 10] | (addr & 0x3FF)]
        low = addr & 0x0FFF
        if 0x0FD8 <= low <= 0x0FEF:
            if (addr & 0x1000) or self.mmc4:
                if low <= 0x0FDF:
                    new = 0
                elif low >= 0x0FE8:
                    new = 1
                else:
                    return v
            elif low == 0x0FD8:
                new = 0
            elif low == 0x0FE8:
                new = 1
            else:
                return v
            if addr & 0x1000:
                if new != self.latch1:
                    self.latch1 = new
                    self._update_chr()
            elif new != self.latch0:
                self.latch0 = new
                self._update_chr()
        return v


class MMC4(MMC2):
    mmc4 = True


class ColorDreams(Mapper):
    def write_reg(self, addr, val):
        self.set_prg32(val & 0x0F)
        self.set_chr8(val >> 4)


class CPROM(Mapper):
    def __init__(self, rom):
        super().__init__(rom)
        self.ensure_chr_ram(16384)
        self.set_chr4(0, 0)
        self.set_chr4(1, 0)

    def write_reg(self, addr, val):
        self.set_chr4(1, val & 3)


class GxROM(Mapper):
    def write_reg(self, addr, val):
        self.set_prg32(val >> 4)
        self.set_chr8(val & 0x0F)


class Mapper34(Mapper):
    """BNROM ($8000 latch) or NINA-001 ($7FFD-$7FFF) by CHR size."""

    def __init__(self, rom):
        super().__init__(rom)
        self.nina = (not rom.has_chr_ram) and len(self.chr) > 8192

    def cpu_write(self, addr, val):
        super().cpu_write(addr, val)
        if self.nina and 0x7FFD <= addr <= 0x7FFF:
            if addr == 0x7FFD:
                self.set_prg32(val & 1)
            elif addr == 0x7FFE:
                self.set_chr4(0, val & 0x0F)
            else:
                self.set_chr4(1, val & 0x0F)

    def write_reg(self, addr, val):
        if not self.nina:
            self.set_prg32(val)


class Bandai74161(Mapper):
    single = False

    def __init__(self, rom):
        super().__init__(rom)
        self.set_prg16(1, -1)

    def write_reg(self, addr, val):
        self.set_prg16(0, (val >> 4) & (7 if self.single else 0x0F))
        self.set_chr8(val & 0x0F)
        if self.single:
            self.mirroring = "one-screen-hi" if (val & 0x80) else "one-screen-lo"


class Bandai152(Bandai74161):
    single = True


class Camerica(Mapper):
    def __init__(self, rom):
        super().__init__(rom)
        self.set_prg16(1, -1)

    def write_reg(self, addr, val):
        if 0x9000 <= addr < 0xA000:
            self.mirroring = "one-screen-hi" if (val & 0x10) else "one-screen-lo"
        elif addr >= 0xC000:
            self.set_prg16(0, val)


class Camerica232(Mapper):
    def __init__(self, rom):
        super().__init__(rom)
        self.outer = 0
        self.inner = 0
        self._update()

    def _update(self):
        self.set_prg16(0, (self.outer << 2) | self.inner)
        self.set_prg16(1, (self.outer << 2) | 3)

    def write_reg(self, addr, val):
        if addr < 0xC000:
            self.outer = (val >> 3) & 3
            if self.header.submapper == 1:      # Aladdin Deck Enhancer
                self.outer = (self.outer >> 1) | ((self.outer & 1) << 1)
        else:
            self.inner = val & 3
        self._update()


class JalecoJF17(Mapper):
    high = False

    def __init__(self, rom):
        super().__init__(rom)
        self.set_prg16(0, 0)
        self.set_prg16(1, -1)

    def write_reg(self, addr, val):
        if val & 0x80:
            self.set_prg16(1 if self.high else 0, val & 0x0F)
        if val & 0x40:
            self.set_chr8(val & 0x0F)


class Irem77(Mapper):
    """Napoleon Senki: 2K CHR-ROM window + 6K CHR-RAM + four-screen RAM."""

    def __init__(self, rom):
        super().__init__(rom)
        self.four_screen = True
        self.nt = list(self._ci)
        self._mirroring = "four-screen"
        self.chr_ram = bytearray(8192)
        self.chr_bank = 0

    def write_reg(self, addr, val):
        self.set_prg32(val & 0x0F)
        self.chr_bank = val >> 4

    def ppu_read(self, addr):
        if addr < 0x0800:
            n = max(1, len(self.chr) >> 11)
            return self.chr[((self.chr_bank % n) << 11) | addr]
        return self.chr_ram[addr]

    def ppu_write(self, addr, val):
        if addr >= 0x0800:
            self.chr_ram[addr] = val


class Irem78(Mapper):
    def __init__(self, rom):
        super().__init__(rom)
        h = rom.header
        self.hv = h.submapper == 3 or h.four_screen
        if h.four_screen:
            self.four_screen = False
            self.mirroring = "horizontal"
        self.set_prg16(1, -1)

    def write_reg(self, addr, val):
        self.set_prg16(0, val & 7)
        self.set_chr8(val >> 4)
        if self.hv:
            self.mirror_vh(not (val & 8))
        else:
            self.mirroring = "one-screen-hi" if (val & 8) else "one-screen-lo"


class NINA0306(Mapper):
    def write_low(self, addr, val):
        if (addr & 0xE100) == 0x4100:
            self.set_prg32((val >> 3) & 1)
            self.set_chr8(val & 7)


class NINA113(Mapper):
    def write_low(self, addr, val):
        if (addr & 0xE100) == 0x4100:
            self.set_prg32((val >> 3) & 7)
            self.set_chr8((val & 7) | ((val >> 3) & 8))
            self.mirror_vh(not (val & 0x80))


class Sunsoft89(Mapper):
    def __init__(self, rom):
        super().__init__(rom)
        self.set_prg16(1, -1)

    def write_reg(self, addr, val):
        self.set_prg16(0, (val >> 4) & 7)
        self.set_chr8((val & 7) | ((val >> 4) & 8))
        self.mirroring = "one-screen-hi" if (val & 8) else "one-screen-lo"


class Sunsoft93(Mapper):
    def __init__(self, rom):
        super().__init__(rom)
        self.set_prg16(1, -1)

    def write_reg(self, addr, val):
        self.set_prg16(0, val >> 4)
        if self.rom.has_chr_ram:
            self.chr_writable = bool(val & 1)


class IremTAMS1(Mapper):
    def __init__(self, rom):
        super().__init__(rom)
        self.set_prg16(0, -1)
        self.set_prg16(1, 0)

    def write_reg(self, addr, val):
        self.set_prg16(1, val & 0x1F)
        self.mirroring = ("one-screen-lo", "horizontal",
                          "vertical", "one-screen-hi")[val >> 6]


class _Latch6000(Mapper):
    """Discrete boards whose only register lives in $6000-$7FFF."""

    def cpu_write(self, addr, val):
        if 0x6000 <= addr < 0x8000:
            self.latch(addr, val)
        elif addr < 0x6000:
            self.write_low(addr, val)

    def cpu_read(self, addr):
        if addr >= 0x8000:
            return self.prg[self.prg_map[(addr >> 13) & 3] | (addr & 0x1FFF)]
        return addr >> 8

    def latch(self, addr, val):
        pass


class JalecoJF13(_Latch6000):
    def latch(self, addr, val):
        if addr < 0x7000:
            self.set_prg32((val >> 4) & 3)
            self.set_chr8((val & 3) | ((val >> 4) & 4))


class Jaleco87(_Latch6000):
    def latch(self, addr, val):
        self.set_chr8(((val & 1) << 1) | ((val >> 1) & 1))


class Jaleco140(_Latch6000):
    def latch(self, addr, val):
        self.set_prg32(val >> 4)
        self.set_chr8(val & 0x0F)


class Sunsoft1(_Latch6000):
    def latch(self, addr, val):
        self.set_chr4(0, val & 7)
        self.set_chr4(1, (val >> 4) & 7)


class VRC1(Mapper):
    def __init__(self, rom):
        super().__init__(rom)
        self.chr_regs = [0, 0]
        self.set_prg8(3, -1)
        self._update()

    def _update(self):
        self.set_chr4(0, self.chr_regs[0])
        self.set_chr4(1, self.chr_regs[1])

    def write_reg(self, addr, val):
        r = addr & 0xF000
        if r == 0x8000:
            self.set_prg8(0, val & 0x0F)
        elif r == 0x9000:
            self.mirror_vh(val & 1)
            self.chr_regs[0] = (self.chr_regs[0] & 0x0F) | ((val << 3) & 0x10)
            self.chr_regs[1] = (self.chr_regs[1] & 0x0F) | ((val << 2) & 0x10)
            self._update()
        elif r == 0xA000:
            self.set_prg8(1, val & 0x0F)
        elif r == 0xC000:
            self.set_prg8(2, val & 0x0F)
        elif r == 0xE000:
            self.chr_regs[0] = (self.chr_regs[0] & 0x10) | (val & 0x0F)
            self._update()
        elif r == 0xF000:
            self.chr_regs[1] = (self.chr_regs[1] & 0x10) | (val & 0x0F)
            self._update()


# --- MMC3 family -------------------------------------------------------------

class MMC3(Mapper):
    def __init__(self, rom):
        super().__init__(rom)
        self.bank_select = 0
        self.regs = [0, 2, 4, 5, 6, 7, 0, 1]
        self.irq_latch = 0
        self.irq_counter = 0
        self.irq_reload = False
        self.irq_enable = False
        # Low G Man checks that $6000 is open bus.
        if rom.header.mapper == 4 and rom.crc in (0x93991433, 0xAF65AA84):
            self.prg_ram_enabled = False
        self._update()

    def _prg_bank(self, b):
        return b

    def _chr_bank(self, b):
        return b

    def _update(self):
        self._update_prg()
        self._update_chr()

    def _update_prg(self):
        r = self.regs
        pb = self._prg_bank
        if self.bank_select & 0x40:
            self.set_prg8(0, pb(-2))
            self.set_prg8(2, pb(r[6]))
        else:
            self.set_prg8(0, pb(r[6]))
            self.set_prg8(2, pb(-2))
        self.set_prg8(1, pb(r[7]))
        self.set_prg8(3, pb(-1))

    def _chr_banks(self):
        r = self.regs
        return (r[0] & 0xFE, r[0] | 1, r[1] & 0xFE, r[1] | 1,
                r[2], r[3], r[4], r[5])

    def _update_chr(self):
        inv = 4 if (self.bank_select & 0x80) else 0
        cb = self._chr_bank
        for i, b in enumerate(self._chr_banks()):
            self.set_chr1(i ^ inv, cb(b))

    def write_reg(self, addr, val):
        odd = addr & 1
        if addr < 0xA000:
            if odd:
                self.regs[self.bank_select & 7] = val
            else:
                self.bank_select = val
            self._update()
        elif addr < 0xC000:
            if not odd:
                self.mirror_vh(val & 1)
        elif addr < 0xE000:
            if odd:
                self.irq_reload = True
                self.irq_counter = 0
            else:
                self.irq_latch = val
        else:
            self.irq_enable = bool(odd)
            if not odd:
                self.irq_pending = False

    def scanline_tick(self):
        if self.irq_counter == 0 or self.irq_reload:
            self.irq_counter = self.irq_latch
            self.irq_reload = False
        else:
            self.irq_counter -= 1
        if self.irq_counter == 0 and self.irq_enable:
            self.irq_pending = True

    def a12_rise(self):
        self.scanline_tick()


class TxSROM(MMC3):
    """Mapper 118: CHR bank bit 7 drives CIRAM A10."""

    def _chr_bank(self, b):
        return b & 0x7F

    def _update_chr(self):
        super()._update_chr()
        r = self.regs
        if self.bank_select & 0x80:
            nts = (r[2], r[3], r[4], r[5])
        else:
            nts = (r[0], r[0], r[1], r[1])
        self.nt = [self._ci[(b >> 7) & 1] for b in nts]

    def write_reg(self, addr, val):
        if 0xA000 <= addr < 0xC000 and not (addr & 1):
            return
        super().write_reg(addr, val)


class TQROM(MMC3):
    """Mapper 119: CHR bank bit 6 selects 8K CHR-RAM instead of CHR-ROM."""

    def __init__(self, rom):
        super().__init__(rom)
        self.add_chr_ram(8192)
        self._update()

    def _update_chr(self):
        inv = 4 if (self.bank_select & 0x80) else 0
        for i, b in enumerate(self._chr_banks()):
            if b & 0x40 and self.chr_ram_base < 1 << 30:
                self.set_chr_ram1(i ^ inv, b & 7)
            else:
                self.set_chr1(i ^ inv, b & 0x3F)


class MMC3Multi47(MMC3):
    """Super Spike V'Ball + Nintendo World Cup."""

    def __init__(self, rom):
        self.block = 0
        super().__init__(rom)

    def _prg_bank(self, b):
        return (b & 0x0F) | (self.block << 4)

    def _chr_bank(self, b):
        return (b & 0x7F) | (self.block << 7)

    def cpu_write(self, addr, val):
        if 0x6000 <= addr < 0x8000:
            self.block = val & 1
            self._update()
        else:
            super().cpu_write(addr, val)


class Namco108(MMC3):
    """Mapper 206 (DxROM / Namco 108): MMC3 subset, no IRQ, fixed mirroring."""

    def write_reg(self, addr, val):
        if addr < 0xA000:
            if addr & 1:
                self.regs[self.bank_select & 7] = val & 0x3F
            else:
                self.bank_select = val & 7
            self._update()

    def scanline_tick(self):
        pass


class Namco3446(Namco108):
    def _update_chr(self):
        r = self.regs
        for i in range(4):
            self.set_chr2(i, r[2 + i])


class Namco88(Namco108):
    def _update_chr(self):
        r = self.regs
        self.set_chr1(0, r[0] & 0x3E)
        self.set_chr1(1, (r[0] & 0x3E) | 1)
        self.set_chr1(2, r[1] & 0x3E)
        self.set_chr1(3, (r[1] & 0x3E) | 1)
        for i in range(4):
            self.set_chr1(4 + i, r[2 + i] | 0x40)


class Namco154(Namco88):
    def write_reg(self, addr, val):
        self.mirroring = "one-screen-hi" if (val & 0x40) else "one-screen-lo"
        super().write_reg(addr, val)


class Namco3425(Namco108):
    def _update_chr(self):
        super()._update_chr()
        r = self.regs
        a = self._ci[(r[0] >> 5) & 1]
        b = self._ci[(r[1] >> 5) & 1]
        self.nt = [a, a, b, b]


class RAMBO1(Mapper):
    """Mapper 64 (Tengen RAMBO-1)."""
    needs_cpu_clock = True

    def __init__(self, rom):
        super().__init__(rom)
        self.bank_select = 0
        self.regs = [0] * 15 + [0xFF]
        self.irq_latch = 0
        self.irq_counter = 0
        self.irq_reload = False
        self.irq_enable = False
        self.cycle_mode = False
        self.prescaler = 0
        self._update()

    def _update(self):
        r = self.regs
        inv = 4 if (self.bank_select & 0x80) else 0
        if self.bank_select & 0x20:
            banks = (r[0], r[8], r[1], r[9], r[2], r[3], r[4], r[5])
        else:
            banks = (r[0] & 0xFE, r[0] | 1, r[1] & 0xFE, r[1] | 1,
                     r[2], r[3], r[4], r[5])
        for i, b in enumerate(banks):
            self.set_chr1(i ^ inv, b)
        if self.bank_select & 0x40:
            self.set_prg8(0, r[15])
            self.set_prg8(1, r[6])
            self.set_prg8(2, r[7])
        else:
            self.set_prg8(0, r[6])
            self.set_prg8(1, r[7])
            self.set_prg8(2, r[15])
        self.set_prg8(3, -1)

    def write_reg(self, addr, val):
        odd = addr & 1
        if addr < 0xA000:
            if odd:
                self.regs[self.bank_select & 0x0F] = val
            else:
                self.bank_select = val
            self._update()
        elif addr < 0xC000:
            if not odd:
                self.mirror_vh(val & 1)
        elif addr < 0xE000:
            if odd:
                self.cycle_mode = bool(val & 1)
                self.irq_reload = True
                self.prescaler = 0
            else:
                self.irq_latch = val
        else:
            self.irq_enable = bool(odd)
            if not odd:
                self.irq_pending = False

    def _tick(self):
        if self.irq_reload:
            self.irq_counter = self.irq_latch + (1 if self.irq_latch else 0)
            self.irq_reload = False
        elif self.irq_counter == 0:
            self.irq_counter = self.irq_latch
        else:
            self.irq_counter -= 1
        if self.irq_counter == 0 and self.irq_enable:
            self.irq_pending = True

    def scanline_tick(self):
        if not self.cycle_mode:
            self._tick()

    def cpu_clock(self, cycles):
        if self.cycle_mode:
            self.prescaler += cycles
            while self.prescaler >= 4:
                self.prescaler -= 4
                self._tick()

    def next_irq(self):
        return 1 if self.cycle_mode and self.irq_enable else self.irq_never


class Tengen037(RAMBO1):
    """Mapper 158: RAMBO-1 with CHR bank bit 7 on CIRAM A10."""

    def _update_nt(self):
        r = self.regs
        if self.bank_select & 0x80:
            nts = (r[2], r[3], r[4], r[5])
        elif self.bank_select & 0x20:
            nts = (r[0], r[8], r[1], r[9])
        else:
            nts = (r[0], r[0], r[1], r[1])
        self.nt = [self._ci[(b >> 7) & 1] for b in nts]

    def _update(self):
        super()._update()
        self._update_nt()

    def write_reg(self, addr, val):
        if 0xA000 <= addr < 0xC000:
            return
        super().write_reg(addr, val)


# --- Famicom Disk System -----------------------------------------------------

class FDS(Mapper):
    """Mapper 20: Famicom Disk System (needs disksys.rom)."""
    needs_cpu_clock = True
    has_audio = True
    SIDE = 65500
    BYTE_CYCLES = 149           # 96.4 kbit/s against a 1.79 MHz CPU clock
    _MOD = (0, 1, 2, 4, None, -4, -2, -1)

    def __init__(self, rom):
        super().__init__(rom)
        self.bios = bytes(rom.prg[0:8192]) or bytes(8192)
        self.ram = bytearray(0x8000)
        self.image = rom.fds if rom.fds is not None else bytearray()
        self.sides = []
        self.side = 0
        self.inserted = True
        self.insert_wait = 0
        self.pos = 0
        self.delay = 0
        self.motor = False
        self.scanning = False
        self.end_of_head = True
        self.gap_ended = False
        self.ctrl = 0
        self.ext_out = 0
        self.disk_io = True
        self.sound_io = True
        self.transfer = False
        self.disk_irq = False
        self.data_in = 0
        self.data_out = 0
        self.crc_byte = 0
        self.irq_repeat = False
        self.irq_enabled = False
        self.timer_irq = False
        self.timer_latch = 0
        self.timer_counter = 0
        # -- wavetable channel
        self.wave = bytearray(64)
        self.wave_write = False
        self.wave_halt = True
        self.env_halt = True
        self.wave_freq = 0
        self.wave_acc = 0
        self.env_speed = 0xE8
        self.master_vol = 0
        self.vol_reg = 0x80
        self.vol_gain = 0
        self.vol_timer = 0
        self.mod_reg = 0x80
        self.mod_gain = 0
        self.mod_timer = 0
        self.mod_freq = 0
        self.mod_halt = True
        self.mod_acc = 0
        self.mod_table = [0] * 32
        self.mod_pos = 0
        self.mod_counter = 0
        self.out = 0
        self.mirroring = "horizontal"
        self._update_prg()
        self._scan_image()

    def _update_prg(self):
        view = memoryview(self.ram)
        self.prg_pages[0] = view[0x2000:0x4000]
        self.prg_pages[1] = view[0x4000:0x6000]
        self.prg_pages[2] = view[0x6000:0x8000]
        self.prg_pages[3] = self.bios

    # -- image parsing ---------------------------------------------------------
    def _scan_image(self):
        """Rebuild the raw track (gaps, start marks, CRC) for every side."""
        self.sides = []
        data = self.image
        for base in range(0, max(len(data), 1), self.SIDE):
            src = bytes(data[base:base + self.SIDE])
            if base and len(src) < 56:
                break
            src = src + bytes(self.SIDE - len(src))
            out = bytearray(28300 // 8)
            i = 0
            size = 0
            while i < len(src):
                t = src[i]
                if t == 1:
                    n = 56
                elif t == 2:
                    n = 2
                elif t == 3:
                    n = 16
                    size = src[i + 13] | (src[i + 14] << 8) if i + 14 < len(src) else 0
                elif t == 4:
                    n = size + 1
                else:
                    break
                out.append(0x80)
                out += src[i:i + n]
                out += b"\x4D\x62"
                out += bytes(976 // 8)
                i += n
            if len(out) < 80000:
                out += bytes(80000 - len(out))
            self.sides.append(out)

    def _flatten(self):
        """Inverse of _scan_image: raw tracks back to a plain .fds image."""
        for n, trk in enumerate(self.sides):
            dst = bytearray()
            i = 0
            size = 0
            while i < len(trk) and len(dst) < self.SIDE:
                while i < len(trk) and trk[i] != 0x80:
                    i += 1
                i += 1
                if i >= len(trk):
                    break
                t = trk[i]
                if t == 1:
                    ln = 56
                elif t == 2:
                    ln = 2
                elif t == 3:
                    ln = 16
                    size = (trk[i + 13] | (trk[i + 14] << 8)
                            if i + 14 < len(trk) else 0)
                elif t == 4:
                    ln = size + 1
                else:
                    break
                dst += trk[i:i + ln]
                i += ln + 2
            dst = dst[:self.SIDE]
            base = n * self.SIDE
            end = min(base + len(dst), len(self.image))
            self.image[base:end] = dst[:end - base]

    # -- drive -----------------------------------------------------------------
    def eject(self):
        self.inserted = False
        self.insert_wait = 0

    def insert(self, side):
        """Swap sides: the BIOS must see the drive empty for a moment."""
        self.side = side % max(1, len(self.sides))
        self.inserted = False
        self.insert_wait = 1800000

    def button_reset(self):
        self.motor = False
        self.disk_irq = False
        self.timer_irq = False
        self.irq_enabled = False
        self.irq_pending = False

    def _sync_irq(self):
        self.irq_pending = self.timer_irq or self.disk_irq

    # -- bus -------------------------------------------------------------------
    def cpu_read(self, addr):
        if addr >= 0xE000:
            return self.bios[addr & 0x1FFF]
        if addr >= 0x6000:
            return self.ram[addr - 0x6000]
        if addr >= 0x4020:
            return self._read_reg(addr)
        return addr >> 8

    def cpu_write(self, addr, val):
        if addr >= 0xE000:
            return
        if addr >= 0x6000:
            self.ram[addr - 0x6000] = val
            return
        if addr >= 0x4020:
            self._write_reg(addr, val)

    def _read_reg(self, addr):
        if addr <= 0x4033 and not self.disk_io:
            return addr >> 8
        if addr == 0x4030:
            v = (0x01 if self.timer_irq else 0) | (0x02 if self.transfer else 0)
            if self.end_of_head:
                v |= 0x40
            v |= 0x80
            self.timer_irq = self.disk_irq = False
            self.transfer = False
            self._sync_irq()
            return v
        if addr == 0x4031:
            self.transfer = False
            self.disk_irq = False
            self._sync_irq()
            return self.data_in
        if addr == 0x4032:
            v = 0x40
            if not self.inserted:
                return v | 0x07
            return v | (0 if self.scanning else 0x02)
        if addr == 0x4033:
            return 0x80 | (self.ext_out & 0x7F)
        if 0x4040 <= addr < 0x4080:
            if self.wave_write:
                return 0x40 | self.wave[addr & 0x3F]
            return 0x40 | self.wave[(self.wave_acc >> 16) & 0x3F]
        if addr == 0x4090:
            return 0x40 | self.vol_gain
        if addr == 0x4092:
            return 0x40 | self.mod_gain
        return addr >> 8

    def _write_reg(self, addr, val):
        if addr == 0x4023:
            self.disk_io = bool(val & 1)
            self.sound_io = bool(val & 2)
            if not self.disk_io:
                self.irq_enabled = False
                self.timer_irq = self.disk_irq = False
                self._sync_irq()
        elif addr < 0x4040:
            if self.disk_io:
                self._write_disk(addr, val)
        elif self.sound_io:
            self._write_sound(addr, val)

    def _write_disk(self, addr, val):
        if addr == 0x4020:
            self.timer_latch = (self.timer_latch & 0xFF00) | val
        elif addr == 0x4021:
            self.timer_latch = (self.timer_latch & 0x00FF) | (val << 8)
        elif addr == 0x4022:
            self.irq_repeat = bool(val & 1)
            self.irq_enabled = bool(val & 2)
            if self.irq_enabled:
                self.timer_counter = self.timer_latch
            else:
                self.timer_irq = False
                self._sync_irq()
        elif addr == 0x4024:
            self.data_out = val
            self.transfer = False
            self.disk_irq = False
            self._sync_irq()
        elif addr == 0x4025:
            self.ctrl = val
            self.motor = bool(val & 1)
            self.mirror_vh(val & 8)
            self.disk_irq = False
            self._sync_irq()
        elif addr == 0x4026:
            self.ext_out = val

    # -- timing -----------------------------------------------------------------
    def cpu_clock(self, cycles):
        if self.irq_enabled:
            self.timer_counter -= cycles
            if self.timer_counter < 0:
                self.timer_irq = True
                self.irq_pending = True
                if self.irq_repeat and self.timer_latch:
                    self.timer_counter %= self.timer_latch + 1
                else:
                    self.timer_counter = self.timer_latch
                    self.irq_enabled = self.irq_repeat
        if self.insert_wait:
            self.insert_wait -= cycles
            if self.insert_wait <= 0:
                self.insert_wait = 0
                self.inserted = True
        if not self.motor or not self.inserted:
            self.end_of_head = True
            self.scanning = False
            return
        c = self.ctrl
        if c & 2 and not self.scanning:
            return
        if self.end_of_head:
            self.delay = 50000
            self.end_of_head = False
            self.pos = 0
            self.gap_ended = False
            return
        self.delay -= cycles
        if self.delay > 0:
            return
        self.scanning = True
        trk = self.sides[self.side]
        irq = c & 0x80
        if c & 4:
            v = trk[self.pos]
            if not c & 0x40:
                self.gap_ended = False
            elif v and not self.gap_ended:
                self.gap_ended = True       # the start mark itself is silent
                irq = 0
            if self.gap_ended:
                self.transfer = True
                self.data_in = v
                if irq:
                    self.disk_irq = True
                    self.irq_pending = True
        else:
            if not c & 0x10:
                self.transfer = True
                v = self.data_out
                self.crc_byte = 0
                if irq:
                    self.disk_irq = True
                    self.irq_pending = True
            else:
                v = (0x4D, 0x62)[self.crc_byte & 1]
                self.crc_byte += 1
            if not c & 0x40:
                v = 0
            trk[self.pos] = v
            self.gap_ended = False
        self.pos += 1
        if self.pos >= len(trk):
            self.motor = False
            self.end_of_head = True
            self.scanning = False
        else:
            self.delay += self.BYTE_CYCLES
            if self.delay <= 0:
                self.delay = 1

    # -- sound ------------------------------------------------------------------
    def _write_sound(self, addr, val):
        if addr < 0x4080:
            if self.wave_write:
                self.wave[addr & 0x3F] = val & 0x3F
        elif addr == 0x4080:
            self.vol_reg = val
            self.vol_timer = 8 * ((val & 0x3F) + 1) * self.env_speed
            if val & 0x80:
                self.vol_gain = val & 0x3F
        elif addr == 0x4082:
            self.wave_freq = (self.wave_freq & 0xF00) | val
        elif addr == 0x4083:
            self.wave_freq = (self.wave_freq & 0x0FF) | ((val & 0x0F) << 8)
            self.wave_halt = bool(val & 0x80)
            self.env_halt = bool(val & 0x40)
            if self.wave_halt:
                self.wave_acc = 0
        elif addr == 0x4084:
            self.mod_reg = val
            self.mod_timer = 8 * ((val & 0x3F) + 1) * self.env_speed
            if val & 0x80:
                self.mod_gain = val & 0x3F
        elif addr == 0x4085:
            self.mod_counter = (val & 0x7F) - (0x80 if val & 0x40 else 0)
        elif addr == 0x4086:
            self.mod_freq = (self.mod_freq & 0xF00) | val
        elif addr == 0x4087:
            self.mod_freq = (self.mod_freq & 0x0FF) | ((val & 0x0F) << 8)
            self.mod_halt = bool(val & 0x80)
            if self.mod_halt:
                self.mod_acc = 0
        elif addr == 0x4088:
            if self.mod_halt:
                self.mod_table[self.mod_pos >> 1] = val & 7
                self.mod_pos = (self.mod_pos + 2) & 63
        elif addr == 0x4089:
            self.wave_write = bool(val & 0x80)
            self.master_vol = val & 3
        elif addr == 0x408A:
            self.env_speed = val

    def audio_clock(self, cycles):
        if not self.env_halt and not self.wave_halt and self.env_speed:
            if not self.vol_reg & 0x80:
                self.vol_timer -= cycles
                if self.vol_timer <= 0:
                    self.vol_timer += 8 * ((self.vol_reg & 0x3F) + 1) * self.env_speed
                    if self.vol_reg & 0x40:
                        if self.vol_gain < 32:
                            self.vol_gain += 1
                    elif self.vol_gain:
                        self.vol_gain -= 1
            if not self.mod_reg & 0x80:
                self.mod_timer -= cycles
                if self.mod_timer <= 0:
                    self.mod_timer += 8 * ((self.mod_reg & 0x3F) + 1) * self.env_speed
                    if self.mod_reg & 0x40:
                        if self.mod_gain < 32:
                            self.mod_gain += 1
                    elif self.mod_gain:
                        self.mod_gain -= 1
        if not self.mod_halt and self.mod_freq:
            self.mod_acc += self.mod_freq * cycles
            while self.mod_acc >= 0x10000:
                self.mod_acc -= 0x10000
                step = self._MOD[self.mod_table[self.mod_pos >> 1]]
                self.mod_pos = (self.mod_pos + 1) & 63
                if step is None:
                    self.mod_counter = 0
                else:
                    self.mod_counter = ((self.mod_counter + step + 64) & 127) - 64
        if self.wave_halt or self.wave_write:
            return
        f = self.wave_freq
        if self.mod_gain and self.mod_counter:
            t = self.mod_counter * self.mod_gain
            r = t & 0x0F
            t >>= 4
            if r and not t & 0x80:
                t += -1 if self.mod_counter < 0 else 2
            if t >= 192:
                t -= 256
            elif t < -64:
                t += 256
            t *= f
            r = t & 0x3F
            t >>= 6
            f = max(0, f + t + (1 if r >= 32 else 0))
        self.wave_acc = (self.wave_acc + f * cycles) & 0x3FFFFF
        self.out = self.wave[self.wave_acc >> 16]

    def audio_output(self):
        g = self.vol_gain
        return (self.out * (32 if g > 32 else g)
                * (30, 20, 15, 12)[self.master_vol] * 4.6e-6)

    def battery_data(self):
        self._flatten()
        return bytes(self.image)

    def load_battery(self, data):
        if len(data) >= len(self.image):
            self.image[:] = data[:len(self.image)]
            self._scan_image()


# --- MMC5 --------------------------------------------------------------------

class MMC5(Mapper):
    split_chr = True
    has_audio = True

    def __init__(self, rom):
        super().__init__(rom)
        if len(self.prg_ram) < 65536:
            self.prg_ram = bytearray(65536)
        self.ram_count8 = len(self.prg_ram) >> 13
        self.exram = bytearray(1024)
        self._exram_page = memoryview(self.exram)
        self._zero_page = bytearray(1024)
        self._fill = bytearray(1024)
        self.prg_mode = 3
        self.chr_mode = 3
        self.prg_regs = [0, 0, 0, 0, 0xFF]
        self.chr_a = [0] * 8
        self.chr_b = [0] * 4
        self.chr_hi = 0
        self.last_b = False
        self.exram_mode = 0
        self.nt_ctrl = 0
        self.fill_tile = 0
        self.fill_attr = 0
        self.ram_protect = [0, 0]
        self.irq_target = 0
        self.irq_enabled = False
        self.irq_flag = False
        self.in_frame = False
        self.line_counter = 0
        self.mul_a = 0xFF
        self.mul_b = 0xFF
        self.slots = [(True, 0)] * 5
        self.chr_map_a = [0] * 8
        self.chr_map_b = [0] * 8
        self.large = False
        self.fetch = 2
        self.pulses = (_Pulse(1), _Pulse(1))
        self.pcm = 0
        self.pcm_read = False
        self.frame_acc = 0
        self._update_prg()
        self._update_chr()
        self._update_fill()
        self._update_nt()

    def _sel(self, v, b, rom=False):
        if rom or (v & 0x80):
            return (False, (b % self.prg_count8) << 13)
        return (True, (b % self.ram_count8) << 13)

    def _update_prg(self):
        r = self.prg_regs
        m = self.prg_mode
        s = [None] * 5
        s[0] = (True, ((r[0] & 7) % self.ram_count8) << 13)
        if m == 0:
            b = r[4] & 0x7C
            for i in range(4):
                s[1 + i] = self._sel(0x80, b + i)
        elif m == 1:
            b = r[2] & 0x7E
            s[1] = self._sel(r[2], b)
            s[2] = self._sel(r[2], b + 1)
            b = r[4] & 0x7E
            s[3] = self._sel(0x80, b)
            s[4] = self._sel(0x80, b + 1)
        elif m == 2:
            b = r[2] & 0x7E
            s[1] = self._sel(r[2], b)
            s[2] = self._sel(r[2], b + 1)
            s[3] = self._sel(r[3], r[3] & 0x7F)
            s[4] = self._sel(0x80, r[4] & 0x7F)
        else:
            for i in range(1, 4):
                s[i] = self._sel(r[i], r[i] & 0x7F)
            s[4] = self._sel(0x80, r[4] & 0x7F)
        self.slots = s
        self.slot_buf = [self.prg_ram if ram else self.prg for ram, _ in s]
        self.slot_off = [off for _, off in s]
        for i, (ram, off) in enumerate(s[1:]):
            self.prg_pages[i] = (memoryview(self.prg_ram)[off:off + 8192] if ram
                                 else self.prg_banks8[off >> 13])

    def ram_page(self):
        if self.ram_protect == [2, 1]:
            off = self.slot_off[0]
            return memoryview(self.prg_ram)[off:off + 8192]
        return None

    def _update_chr(self):
        a, b, m = self.chr_a, self.chr_b, self.chr_mode
        cnt = self.chr_count1

        def off(bank):
            return (bank % cnt) << 10

        if m == 0:
            ma = [off(a[7] * 8 + i) for i in range(8)]
            mb = [off(b[3] * 8 + i) for i in range(8)]
        elif m == 1:
            ma = [off(a[3] * 4 + i) for i in range(4)] + \
                 [off(a[7] * 4 + i) for i in range(4)]
            mb = [off(b[3] * 4 + i) for i in range(4)] * 2
        elif m == 2:
            ma = []
            for r in (a[1], a[3], a[5], a[7]):
                ma += [off(r * 2), off(r * 2 + 1)]
            mb = [off(b[1] * 2), off(b[1] * 2 + 1),
                  off(b[3] * 2), off(b[3] * 2 + 1)] * 2
        else:
            ma = [off(x) for x in a]
            mb = [off(x) for x in b] * 2
        self.chr_map_a = ma
        self.chr_map_b = mb
        self.set_fetch(self.fetch, self.large)

    def set_fetch(self, phase, large):
        self.large = bool(large)
        self.fetch = phase
        if large and phase == 0:
            self.chr_map = self.chr_map_b
        elif large and phase == 1:
            self.chr_map = self.chr_map_a
        else:
            self.chr_map = self.chr_map_b if self.last_b else self.chr_map_a

    def _update_fill(self):
        a = self.fill_attr & 3
        self._fill[0:960] = bytes((self.fill_tile,)) * 960
        self._fill[960:1024] = bytes((a | (a << 2) | (a << 4) | (a << 6),)) * 64

    def _update_nt(self):
        pages = []
        for i in range(4):
            s = (self.nt_ctrl >> (i * 2)) & 3
            if s < 2:
                pages.append(self._ci[s])
            elif s == 2:
                if self.exram_mode >= 2:
                    pages.append(self._zero_page)
                else:
                    pages.append(self._exram_page)
            else:
                pages.append(self._fill)
        self.nt = pages

    def ext_attr(self, nt_off, tile, fine_y):
        e = self.exram[nt_off]
        bank = (e & 0x3F) | (self.chr_hi << 6)
        n = len(self.chr)
        a = ((bank << 12) | (tile << 4) | fine_y) % n
        return self.chr[a], self.chr[(a + 8) % n], e >> 6

    def cpu_read(self, addr):
        if addr >= 0x6000:
            i = (addr >> 13) - 3
            return self.slot_buf[i][self.slot_off[i] | (addr & 0x1FFF)]
        if addr >= 0x5C00:
            if self.exram_mode >= 2:
                return self.exram[addr - 0x5C00]
            return addr >> 8
        if addr == 0x5204:
            v = (0x80 if self.irq_flag else 0) | (0x40 if self.in_frame else 0)
            self.irq_flag = False
            self.irq_pending = False
            return v
        if addr == 0x5205:
            return (self.mul_a * self.mul_b) & 0xFF
        if addr == 0x5206:
            return (self.mul_a * self.mul_b) >> 8
        if addr == 0x5015:
            p0, p1 = self.pulses
            return (1 if p0.length_counter else 0) | (2 if p1.length_counter else 0)
        return addr >> 8

    def cpu_write(self, addr, val):
        if addr >= 0x6000:
            is_ram, off = self.slots[(addr >> 13) - 3]
            if is_ram and self.ram_protect[0] == 2 and self.ram_protect[1] == 1:
                self.prg_ram[off | (addr & 0x1FFF)] = val
            return
        if addr >= 0x5C00:
            if self.exram_mode != 3:
                self.exram[addr - 0x5C00] = val
            return
        if addr < 0x5100:
            self._audio_write(addr, val)
            return
        if addr == 0x5100:
            self.prg_mode = val & 3
            self._update_prg()
        elif addr == 0x5101:
            self.chr_mode = val & 3
            self._update_chr()
        elif addr == 0x5102:
            self.ram_protect[0] = val & 3
        elif addr == 0x5103:
            self.ram_protect[1] = val & 3
        elif addr == 0x5104:
            self.exram_mode = val & 3
            self._update_nt()
        elif addr == 0x5105:
            self.nt_ctrl = val
            self._update_nt()
        elif addr == 0x5106:
            self.fill_tile = val
            self._update_fill()
        elif addr == 0x5107:
            self.fill_attr = val & 3
            self._update_fill()
        elif 0x5113 <= addr <= 0x5117:
            self.prg_regs[addr - 0x5113] = val
            self._update_prg()
        elif 0x5120 <= addr <= 0x5127:
            self.chr_a[addr - 0x5120] = val | (self.chr_hi << 8)
            self.last_b = False
            self._update_chr()
        elif 0x5128 <= addr <= 0x512B:
            self.chr_b[addr - 0x5128] = val | (self.chr_hi << 8)
            self.last_b = True
            self._update_chr()
        elif addr == 0x5130:
            self.chr_hi = val & 3
        elif addr == 0x5203:
            self.irq_target = val
        elif addr == 0x5204:
            self.irq_enabled = bool(val & 0x80)
            self.irq_pending = self.irq_flag and self.irq_enabled
        elif addr == 0x5205:
            self.mul_a = val
        elif addr == 0x5206:
            self.mul_b = val

    def _audio_write(self, addr, val):
        if addr <= 0x5007:
            p = self.pulses[(addr >> 2) & 1]
            r = addr & 3
            if r == 0:
                p.write_reg0(val)
            elif r == 2:
                p.write_reg2(val)
            elif r == 3:
                p.write_reg3(val)
        elif addr == 0x5010:
            self.pcm_read = bool(val & 1)
        elif addr == 0x5011:
            if val and not self.pcm_read:
                self.pcm = val
        elif addr == 0x5015:
            for i, p in enumerate(self.pulses):
                p.enabled = bool(val & (1 << i))
                if not p.enabled:
                    p.length_counter = 0

    def line_start(self, line, rendering):
        # The MMC5 recognises a new line on the first fetches of that line.
        if line < 240 and rendering:
            if not self.in_frame:
                self.in_frame = True
                self.line_counter = 0
                self.irq_flag = False
            else:
                self.line_counter += 1
            if self.irq_target and self.line_counter == self.irq_target:
                self.irq_flag = True
            self.irq_pending = self.irq_flag and self.irq_enabled
        else:
            self.in_frame = False

    def audio_clock(self, cycles):
        p0, p1 = self.pulses
        if p0.enabled:
            p0.clock_timer(cycles)
        if p1.enabled:
            p1.clock_timer(cycles)
        self.frame_acc += cycles
        while self.frame_acc >= 7457:
            self.frame_acc -= 7457
            for p in self.pulses:
                p.clock_envelope()
                p.clock_length()

    def audio_output(self):
        p0, p1 = self.pulses
        return (p0.output() + p1.output()) * 0.0086 + self.pcm * 0.0004


# --- Konami VRC family -------------------------------------------------------

class _VrcIrqMixin:
    def _irq_init(self):
        self.irq_latch = 0
        self.irq_counter = 0
        self.irq_enabled = False
        self.irq_enable_after = False
        self.irq_cycle_mode = False
        self.irq_prescaler = 341

    def _irq_control(self, val):
        self.irq_enable_after = bool(val & 1)
        self.irq_enabled = bool(val & 2)
        self.irq_cycle_mode = bool(val & 4)
        if self.irq_enabled:
            self.irq_counter = self.irq_latch
            self.irq_prescaler = 341
        self.irq_pending = False

    def _irq_ack(self):
        self.irq_pending = False
        self.irq_enabled = self.irq_enable_after

    def next_irq(self):
        if not self.irq_enabled:
            return self.irq_never
        ticks = 0x100 - self.irq_counter
        if self.irq_cycle_mode:
            return ticks
        return ((ticks - 1) * 341 + self.irq_prescaler + 2) // 3

    def cpu_clock(self, cycles):
        if not self.irq_enabled:
            return
        if self.irq_cycle_mode:
            ticks = cycles
        else:
            self.irq_prescaler -= cycles * 3
            ticks = 0
            while self.irq_prescaler <= 0:
                self.irq_prescaler += 341
                ticks += 1
            if not ticks:
                return
        c = self.irq_counter + ticks
        if c > 0xFF:
            self.irq_pending = True
            c = self.irq_latch + (c - 0x100) % (0x100 - self.irq_latch)
        self.irq_counter = c


_VRC_PINS = {
    21: ((1, 6), (2, 7)),
    22: ((1,), (0,)),
    23: ((0, 2), (1, 3)),
    25: ((1, 3), (0, 2)),
}


class VRC4(_VrcIrqMixin, Mapper):
    """VRC2 / VRC4 on mappers 21, 22, 23 and 25 (all pin variants OR-ed)."""
    needs_cpu_clock = True

    def __init__(self, rom):
        super().__init__(rom)
        m = rom.header.mapper
        self.pins = _VRC_PINS.get(m, _VRC_PINS[23])
        self.chr_shift = 1 if m == 22 else 0
        h = rom.header
        self.vrc2 = m == 22 or (m in (23, 25) and h.submapper == 3)
        self.prg_regs = [0, 0]
        self.prg_swap = False
        self.chr_regs = [0] * 8
        self._irq_init()
        self._update_prg()
        for i in range(8):
            self.set_chr1(i, 0)

    def _update_prg(self):
        if self.prg_swap:
            self.set_prg8(0, -2)
            self.set_prg8(2, self.prg_regs[0])
        else:
            self.set_prg8(0, self.prg_regs[0])
            self.set_prg8(2, -2)
        self.set_prg8(1, self.prg_regs[1])
        self.set_prg8(3, -1)

    def write_reg(self, addr, val):
        p0, p1 = self.pins
        b0 = 0
        for p in p0:
            b0 |= (addr >> p) & 1
        b1 = 0
        for p in p1:
            b1 |= (addr >> p) & 1
        r = (b1 << 1) | b0
        base = addr & 0xF000
        if base == 0x8000:
            self.prg_regs[0] = val & 0x1F
            self._update_prg()
        elif base == 0x9000:
            if r < 2 or self.vrc2:
                # VRC2 has a single mirroring bit (Wai Wai World writes $FF).
                self.mirror4(val & 1 if self.vrc2 or val == 0xFF else val)
            elif r == 2:
                self.prg_swap = bool(val & 2)
                self._update_prg()
        elif base == 0xA000:
            self.prg_regs[1] = val & 0x1F
            self._update_prg()
        elif base <= 0xE000:
            idx = ((base - 0xB000) >> 11) | (r >> 1)
            c = self.chr_regs[idx]
            if r & 1:
                c = (c & 0x0F) | ((val & 0x1F) << 4)
            else:
                c = (c & 0x1F0) | (val & 0x0F)
            self.chr_regs[idx] = c
            self.set_chr1(idx, c >> self.chr_shift)
        else:
            if r == 0:
                self.irq_latch = (self.irq_latch & 0xF0) | (val & 0x0F)
            elif r == 1:
                self.irq_latch = (self.irq_latch & 0x0F) | ((val & 0x0F) << 4)
            elif r == 2:
                self._irq_control(val)
            else:
                self._irq_ack()


class _VRC6Pulse:
    __slots__ = ("vol", "duty", "mode", "period", "enabled", "timer", "step")

    def __init__(self):
        self.vol = self.duty = self.mode = self.period = 0
        self.enabled = False
        self.timer = 1
        self.step = 15

    def write(self, r, val):
        if r == 0:
            self.mode = val & 0x80
            self.duty = (val >> 4) & 7
            self.vol = val & 0x0F
        elif r == 1:
            self.period = (self.period & 0xF00) | val
        else:
            self.period = (self.period & 0xFF) | ((val & 0x0F) << 8)
            self.enabled = bool(val & 0x80)
            if not self.enabled:
                self.step = 15

    def clock(self, cycles):
        if not self.enabled:
            return
        t = self.timer - cycles
        if t > 0:
            self.timer = t
            return
        p = self.period + 1
        n = 1 + (-t) // p
        self.timer = t + n * p
        self.step = (self.step - n) & 15

    def output(self):
        if self.enabled and (self.mode or self.step <= self.duty):
            return self.vol
        return 0


class _VRC6Saw:
    __slots__ = ("rate", "period", "enabled", "timer", "sub", "acc")

    def __init__(self):
        self.rate = self.period = self.sub = self.acc = 0
        self.enabled = False
        self.timer = 1

    def write(self, r, val):
        if r == 0:
            self.rate = val & 0x3F
        elif r == 1:
            self.period = (self.period & 0xF00) | val
        else:
            self.period = (self.period & 0xFF) | ((val & 0x0F) << 8)
            self.enabled = bool(val & 0x80)
            if not self.enabled:
                self.acc = 0
                self.sub = 0

    def clock(self, cycles):
        if not self.enabled:
            return
        t = self.timer - cycles
        if t > 0:
            self.timer = t
            return
        p = self.period + 1
        n = 1 + (-t) // p
        self.timer = t + n * p
        for _ in range(n):
            self.sub += 1
            if self.sub == 14:
                self.sub = 0
                self.acc = 0
            elif not (self.sub & 1):
                self.acc = (self.acc + self.rate) & 0xFF

    def output(self):
        return (self.acc >> 3) if self.enabled else 0


class VRC6(_VrcIrqMixin, Mapper):
    needs_cpu_clock = True
    has_audio = True

    def __init__(self, rom):
        super().__init__(rom)
        self.swap = rom.header.mapper == 26
        self._irq_init()
        self.p1 = _VRC6Pulse()
        self.p2 = _VRC6Pulse()
        self.saw = _VRC6Saw()
        self.halt = False
        self.set_prg16(0, 0)
        self.set_prg8(2, 0)
        self.set_prg8(3, -1)
        for i in range(8):
            self.set_chr1(i, i)

    def write_reg(self, addr, val):
        if self.swap:
            addr = (addr & 0xFFFC) | ((addr & 1) << 1) | ((addr >> 1) & 1)
        base = addr & 0xF000
        r = addr & 3
        if base == 0x8000:
            self.set_prg16(0, val & 0x0F)
        elif base == 0x9000:
            if r < 3:
                self.p1.write(r, val)
            else:
                self.halt = bool(val & 1)
        elif base == 0xA000:
            if r < 3:
                self.p2.write(r, val)
        elif base == 0xB000:
            if r < 3:
                self.saw.write(r, val)
            else:
                self.mirror4((val >> 2) & 3)
                self.prg_ram_enabled = bool(val & 0x80)
        elif base == 0xC000:
            self.set_prg8(2, val & 0x1F)
        elif base == 0xD000:
            self.set_chr1(r, val)
        elif base == 0xE000:
            self.set_chr1(4 + r, val)
        else:
            if r == 0:
                self.irq_latch = val
            elif r == 1:
                self._irq_control(val)
            elif r == 2:
                self._irq_ack()

    def audio_clock(self, cycles):
        if self.halt:
            return
        self.p1.clock(cycles)
        self.p2.clock(cycles)
        self.saw.clock(cycles)

    def audio_output(self):
        return (self.p1.output() + self.p2.output() + self.saw.output()) * 0.0068


class VRC7(_VrcIrqMixin, Mapper):
    needs_cpu_clock = True

    def __init__(self, rom):
        super().__init__(rom)
        self._irq_init()
        self.set_prg8(3, -1)

    def write_reg(self, addr, val):
        hi = 1 if (addr & 0x18) else 0
        base = addr & 0xF000
        if base == 0x8000:
            self.set_prg8(hi, val & 0x3F)
        elif base == 0x9000:
            if not hi:
                self.set_prg8(2, val & 0x3F)
        elif base <= 0xD000:
            self.set_chr1(((base - 0xA000) >> 11) | hi, val)
        elif base == 0xE000:
            if hi:
                self.irq_latch = val
            else:
                self.mirror4(val)
                self.prg_ram_enabled = bool(val & 0x80)
        else:
            if hi:
                self._irq_ack()
            else:
                self._irq_control(val)


class VRC3(Mapper):
    needs_cpu_clock = True

    def __init__(self, rom):
        super().__init__(rom)
        self.latch = 0
        self.counter = 0
        self.mode8 = False
        self.enabled = False
        self.enable_after = False
        self.set_prg16(1, -1)

    def write_reg(self, addr, val):
        base = addr & 0xF000
        if base <= 0xB000:
            shift = ((base - 0x8000) >> 12) * 4
            self.latch = (self.latch & ~(0xF << shift)) | ((val & 0x0F) << shift)
        elif base == 0xC000:
            self.enable_after = bool(val & 1)
            self.enabled = bool(val & 2)
            self.mode8 = bool(val & 4)
            if self.enabled:
                self.counter = self.latch
            self.irq_pending = False
        elif base == 0xD000:
            self.irq_pending = False
            self.enabled = self.enable_after
        elif base == 0xF000:
            self.set_prg16(0, val & 7)

    def next_irq(self):
        if not self.enabled:
            return self.irq_never
        if self.mode8:
            return 0x100 - (self.counter & 0xFF)
        return 0x10000 - self.counter

    def cpu_clock(self, cycles):
        if not self.enabled:
            return
        if self.mode8:
            lat = self.latch & 0xFF
            lo = (self.counter & 0xFF) + cycles
            if lo > 0xFF:
                self.irq_pending = True
                lo = lat + (lo - 0x100) % (0x100 - lat)
            self.counter = (self.counter & 0xFF00) | lo
        else:
            c = self.counter + cycles
            if c > 0xFFFF:
                self.irq_pending = True
                c = self.latch + (c - 0x10000) % (0x10000 - self.latch)
            self.counter = c


# --- Bandai / Jaleco / Namco / Irem / Taito / Sunsoft ASICs -----------------

class _EEPROM24:
    """24C01 / 24C02 serial EEPROM as wired to the Bandai LZ93D50."""

    def __init__(self, size):
        self.data = bytearray(size)
        self.small = size == 128
        self.scl = self.sda = 1
        self.out = 1
        self.phase = 0          # 0 idle, 1 device, 2 address, 3 write, 4 read
        self.bits = 0
        self.shift = 0
        self.addr = 0
        self.ack = False

    def write(self, scl, sda):
        if self.scl and scl and sda != self.sda:
            # SDA edge while SCL is high: START (falling) or STOP (rising).
            self.phase = 0 if sda else 1
            self.bits = 0
            self.shift = 0
            self.ack = False
            self.out = 1
        elif scl and not self.scl:
            self._rise(sda)
        elif self.scl and not scl:
            self._fall()
        self.scl, self.sda = scl, sda

    def _rise(self, sda):
        if self.phase == 0:
            return
        if self.ack:
            if self.phase == 4 and self.bits == 9 and sda:
                self.phase = 0          # master NAK ends a read
            return
        if self.phase == 4:
            self.bits += 1
            return
        if self.small:
            self.shift |= sda << self.bits
        else:
            self.shift = ((self.shift << 1) | sda) & 0xFF
        self.bits += 1

    def _fall(self):
        if self.phase == 0:
            self.out = 1
            return
        if self.ack:
            self.ack = False
            self.bits = 0
            self.shift = 0
            self.out = 1
            if self.phase == 4:
                self._drive()
            return
        if self.phase == 4:
            if self.bits >= 8:
                self.addr = (self.addr + 1) % len(self.data)
                self.ack = True
                self.bits = 9
                self.out = 1
            else:
                self._drive()
            return
        if self.bits < 8:
            return
        v = self.shift
        self.ack = True
        self.out = 0
        if self.phase == 1:
            if self.small:
                self.addr = v & 0x7F
                self.phase = 4 if v & 0x80 else 3
            elif (v & 0xF0) != 0xA0:
                self.phase = 0
                self.ack = False
                self.out = 1
            else:
                self.phase = 4 if v & 1 else 2
        elif self.phase == 2:
            self.addr = v % len(self.data)
            self.phase = 3
        else:
            self.data[self.addr] = v
            page = 3 if self.small else 7
            self.addr = (self.addr & ~page) | ((self.addr + 1) & page)

    def _drive(self):
        n = self.bits if self.small else 7 - self.bits
        self.out = (self.data[self.addr] >> n) & 1


class BandaiFCG(Mapper):
    """Mappers 16 / 153 / 157 / 159 (FCG-1/2, LZ93D50, Datach)."""
    needs_cpu_clock = True

    def __init__(self, rom):
        super().__init__(rom)
        h = rom.header
        m = h.mapper
        self.mode153 = m in (153, 157)
        self.chr_regs = [0] * 8
        self.prg_reg = 0
        self.irq_enabled = False
        self.irq_counter = 0
        self.irq_latch = 0
        self.scl = 0
        # Submapper 4 is the FCG-1/2 board, which has no EEPROM socket.
        self.eeprom = None
        self.eeprom2 = None
        if m == 159:
            self.eeprom = _EEPROM24(128)
        elif m == 157 or (m == 16 and h.submapper != 4):
            self.eeprom = _EEPROM24(256)
        if m == 157:
            self.eeprom2 = _EEPROM24(128)
        if self.eeprom is not None:
            h.battery = True
        self._update()

    def _update(self):
        if self.mode153:
            outer = 0
            if self.header.mapper == 153 and any(r & 1 for r in self.chr_regs[:4]):
                outer = 0x10
            self.set_prg16(0, outer | (self.prg_reg & 0x0F))
            self.set_prg16(1, outer | 0x0F)
        else:
            self.set_prg16(0, self.prg_reg & 0x0F)
            self.set_prg16(1, -1)
            for i in range(8):
                self.set_chr1(i, self.chr_regs[i])

    def _reg(self, addr, val, lz):
        r = addr & 0x0F
        if r < 8:
            self.chr_regs[r] = val
            if self.eeprom2 is not None and r == 0:
                self.scl = (val >> 3) & 1
                self.eeprom2.write(self.scl, self.eeprom2.sda)
            self._update()
        elif r == 8:
            self.prg_reg = val
            self._update()
        elif r == 9:
            self.mirror4(val)
        elif r == 0x0A:
            self.irq_enabled = bool(val & 1)
            self.irq_pending = False
            if lz:
                self.irq_counter = self.irq_latch
        elif r == 0x0B:
            if lz:
                self.irq_latch = (self.irq_latch & 0xFF00) | val
            else:
                self.irq_counter = (self.irq_counter & 0xFF00) | val
        elif r == 0x0C:
            if lz:
                self.irq_latch = (self.irq_latch & 0x00FF) | (val << 8)
            else:
                self.irq_counter = (self.irq_counter & 0x00FF) | (val << 8)
        elif r == 0x0D:
            if self.header.mapper == 153:
                self.prg_ram_enabled = bool(val & 0x20)
            elif self.eeprom is not None:
                self.eeprom.write((val >> 5) & 1, (val >> 6) & 1)
                if self.eeprom2 is not None:
                    self.eeprom2.write(self.scl, (val >> 6) & 1)

    def cpu_read(self, addr):
        if 0x6000 <= addr < 0x8000 and self.header.mapper != 153:
            bit = 0
            if self.eeprom is not None:
                bit = self.eeprom.out
                if self.eeprom2 is not None:
                    bit |= self.eeprom2.out
            return ((addr >> 8) & 0xE7) | (bit << 4)
        return super().cpu_read(addr)

    def cpu_write(self, addr, val):
        if addr >= 0x8000:
            self._reg(addr, val, True)
        elif addr >= 0x6000:
            if self.header.mapper == 153:
                if self.prg_ram_enabled:
                    self.prg_ram[addr & 0x1FFF] = val
            else:
                self._reg(addr, val, False)

    def cpu_clock(self, cycles):
        if self.irq_enabled:
            c = self.irq_counter - cycles
            if c < 0:
                self.irq_pending = True
                c &= 0xFFFF
            self.irq_counter = c

    def next_irq(self):
        return self.irq_counter + 1 if self.irq_enabled else self.irq_never

    def battery_data(self):
        if self.eeprom is None:
            return super().battery_data()
        extra = bytes(self.eeprom2.data) if self.eeprom2 is not None else b""
        return bytes(self.eeprom.data) + extra

    def load_battery(self, data):
        if self.eeprom is None:
            super().load_battery(data)
            return
        n = len(self.eeprom.data)
        part = data[:n]
        self.eeprom.data[:len(part)] = part
        if self.eeprom2 is not None:
            part = data[n:n + 128]
            self.eeprom2.data[:len(part)] = part


class JalecoSS88006(Mapper):
    needs_cpu_clock = True

    def __init__(self, rom):
        super().__init__(rom)
        self.prg_regs = [0, 0, 0]
        self.chr_regs = [0] * 8
        self.irq_reload = 0
        self.irq_counter = 0
        self.irq_mask = 0xFFFF
        self.irq_enabled = False
        for i in range(3):
            self.set_prg8(i, 0)
        self.set_prg8(3, -1)

    @staticmethod
    def _nib(regs, idx, high, val):
        if high:
            regs[idx] = (regs[idx] & 0x0F) | ((val & 0x0F) << 4)
        else:
            regs[idx] = (regs[idx] & 0xF0) | (val & 0x0F)
        return regs[idx]

    def write_reg(self, addr, val):
        a = addr & 0xF003
        base = a & 0xF000
        if base == 0x8000 or (base == 0x9000 and (a & 3) < 2):
            idx = ((base - 0x8000) >> 11) | ((a & 3) >> 1)
            self.set_prg8(idx, self._nib(self.prg_regs, idx, a & 1, val))
        elif a == 0x9002:
            self.prg_ram_enabled = bool(val & 1)
            self.prg_ram_writable = bool(val & 2)
        elif 0xA000 <= base <= 0xD000:
            idx = ((base - 0xA000) >> 11) | ((a & 3) >> 1)
            self.set_chr1(idx, self._nib(self.chr_regs, idx, a & 1, val))
        elif base == 0xE000:
            shift = (a & 3) * 4
            self.irq_reload = ((self.irq_reload & ~(0xF << shift))
                               | ((val & 0x0F) << shift))
        elif a == 0xF000:
            self.irq_pending = False
            self.irq_counter = self.irq_reload
        elif a == 0xF001:
            self.irq_pending = False
            self.irq_enabled = bool(val & 1)
            self.irq_mask = (0x000F if val & 8 else 0x00FF if val & 4
                             else 0x0FFF if val & 2 else 0xFFFF)
        elif a == 0xF002:
            self.mirroring = ("horizontal", "vertical",
                              "one-screen-lo", "one-screen-hi")[val & 3]

    def cpu_clock(self, cycles):
        if not self.irq_enabled:
            return
        m = self.irq_mask
        c = self.irq_counter & m
        if c > cycles:
            c -= cycles
        else:
            self.irq_pending = True
            c = (c - cycles) & m
        self.irq_counter = (self.irq_counter & ~m) | c

    def next_irq(self):
        if not self.irq_enabled:
            return self.irq_never
        return max(1, self.irq_counter & self.irq_mask)


class Namco163(Mapper):
    """Mapper 19 (Namco 129/163) and 210 (Namco 175/340)."""
    needs_cpu_clock = True

    def __init__(self, rom):
        super().__init__(rom)
        h = rom.header
        self.is163 = h.mapper == 19
        self.mirror340 = h.mapper == 210 and h.submapper == 2
        self.chip_ram = bytearray(128)
        self.ram_addr = 0
        self.ram_inc = False
        self.irq_counter = 0
        self.irq_enabled = False
        self._irq_low = 0
        self.nt_regs = [0xE0, 0xE0, 0xE1, 0xE1]
        self.chr_regs = [0] * 8
        self.chr_no_ciram = 0
        for i in range(3):
            self.set_prg8(i, 0)
        self.set_prg8(3, -1)
        if self.is163:
            self.mirroring = h.mirroring
        self._update_chr()

    def _update_nt(self):
        pages = []
        for v in self.nt_regs:
            pages.append(self._ci[v & 1] if v >= 0xE0 else self.chr_page_copy(v))
        self.nt = pages

    def _update_chr(self):
        """Banks $E0-$FF select console RAM unless $E800 D6/D7 forbid it."""
        self.chr_ci = [None] * 8
        for i, b in enumerate(self.chr_regs):
            if (self.is163 and b >= 0xE0
                    and not self.chr_no_ciram & (0x80 if i & 4 else 0x40)):
                self.chr_ci[i] = self._ci[b & 1]
            else:
                self.set_chr1(i, b)
        self.plain_chr = not any(p is not None for p in self.chr_ci)

    def ppu_read(self, addr):
        page = self.chr_ci[addr >> 10]
        if page is not None:
            return page[addr & 0x3FF]
        return self.chr[self.chr_map[addr >> 10] | (addr & 0x3FF)]

    def ppu_write(self, addr, val):
        page = self.chr_ci[addr >> 10]
        if page is not None:
            page[addr & 0x3FF] = val
        else:
            super().ppu_write(addr, val)

    def read_low(self, addr):
        if not self.is163:
            return addr >> 8
        if 0x4800 <= addr < 0x5000:
            v = self.chip_ram[self.ram_addr]
            if self.ram_inc:
                self.ram_addr = (self.ram_addr + 1) & 0x7F
            return v
        if 0x5000 <= addr < 0x5800:
            self._irq_low = self.irq_counter & 0xFF
            return self._irq_low
        if 0x5800 <= addr < 0x6000:
            return (self.irq_counter >> 8) | (0x80 if self.irq_enabled else 0)
        return addr >> 8

    def write_low(self, addr, val):
        if not self.is163:
            return
        if 0x4800 <= addr < 0x5000:
            self.chip_ram[self.ram_addr] = val
            if self.ram_inc:
                self.ram_addr = (self.ram_addr + 1) & 0x7F
        elif 0x5000 <= addr < 0x5800:
            self.irq_counter = (self.irq_counter & 0x7F00) | val
            self.irq_pending = False
        elif 0x5800 <= addr < 0x6000:
            self.irq_counter = (self.irq_counter & 0x00FF) | ((val & 0x7F) << 8)
            self.irq_enabled = bool(val & 0x80)
            self.irq_pending = False

    def write_reg(self, addr, val):
        r = (addr >> 11) & 0x0F
        if r < 8:
            self.chr_regs[r] = val
            self._update_chr()
        elif r < 12:
            if self.is163:
                self.nt_regs[r - 8] = val
                self._update_nt()
        elif r == 12:
            self.set_prg8(0, val & 0x3F)
            if self.mirror340 or (not self.is163 and val >> 6
                                  and self.header.submapper == 0):
                self.mirror340 = True
                self.mirroring = ("one-screen-lo", "vertical",
                                  "horizontal", "one-screen-hi")[val >> 6]
        elif r == 13:
            self.set_prg8(1, val & 0x3F)
            if (self.chr_no_ciram ^ val) & 0xC0:
                self.chr_no_ciram = val & 0xC0
                self._update_chr()
        elif r == 14:
            self.set_prg8(2, val & 0x3F)
        elif r == 15:
            self.ram_addr = val & 0x7F
            self.ram_inc = bool(val & 0x80)

    def cpu_clock(self, cycles):
        if self.irq_enabled and self.irq_counter < 0x7FFF:
            c = self.irq_counter + cycles
            if c >= 0x7FFF:
                c = 0x7FFF
                self.irq_pending = True
            self.irq_counter = c

    def next_irq(self):
        if self.irq_enabled and self.irq_counter < 0x7FFF:
            return 0x7FFF - self.irq_counter
        return self.irq_never

    def battery_data(self):
        return bytes(self.prg_ram) + bytes(self.chip_ram)

    def load_battery(self, data):
        n = len(self.prg_ram)
        super().load_battery(data[:n])
        extra = data[n:n + 128]
        self.chip_ram[:len(extra)] = extra


class IremG101(Mapper):
    def __init__(self, rom):
        super().__init__(rom)
        self.prg_regs = [0, 0]
        self.mode = 0
        self._update()
        if rom.header.submapper == 1:
            self.mirroring = "one-screen-lo"

    def _update(self):
        if self.mode:
            self.set_prg8(0, -2)
            self.set_prg8(2, self.prg_regs[0])
        else:
            self.set_prg8(0, self.prg_regs[0])
            self.set_prg8(2, -2)
        self.set_prg8(1, self.prg_regs[1])
        self.set_prg8(3, -1)

    def write_reg(self, addr, val):
        base = addr & 0xF000
        if base == 0x8000:
            self.prg_regs[0] = val & 0x1F
            self._update()
        elif base == 0x9000:
            self.mode = (val >> 1) & 1
            if self.header.submapper != 1:
                self.mirror_vh(val & 1)
            self._update()
        elif base == 0xA000:
            self.prg_regs[1] = val & 0x1F
            self._update()
        elif base == 0xB000:
            self.set_chr1(addr & 7, val)


class IremH3001(Mapper):
    needs_cpu_clock = True

    def __init__(self, rom):
        super().__init__(rom)
        self.irq_enabled = False
        self.irq_counter = 0
        self.irq_latch = 0
        for i in range(3):
            self.set_prg8(i, i)
        self.set_prg8(3, -1)

    def write_reg(self, addr, val):
        if addr == 0x8000:
            self.set_prg8(0, val)
        elif addr == 0x9001:
            self.mirror_vh(val & 0x80)
        elif addr == 0x9003:
            self.irq_enabled = bool(val & 0x80)
            self.irq_pending = False
        elif addr == 0x9004:
            self.irq_counter = self.irq_latch
            self.irq_pending = False
        elif addr == 0x9005:
            self.irq_latch = (self.irq_latch & 0x00FF) | (val << 8)
        elif addr == 0x9006:
            self.irq_latch = (self.irq_latch & 0xFF00) | val
        elif addr == 0xA000:
            self.set_prg8(1, val)
        elif 0xB000 <= addr <= 0xB007:
            self.set_chr1(addr & 7, val)
        elif addr == 0xC000:
            self.set_prg8(2, val)

    def cpu_clock(self, cycles):
        if self.irq_enabled and self.irq_counter:
            c = self.irq_counter - cycles
            if c <= 0:
                c = 0
                self.irq_pending = True
            self.irq_counter = c

    def next_irq(self):
        if self.irq_enabled and self.irq_counter:
            return self.irq_counter
        return self.irq_never


class TaitoTC0190(Mapper):
    tc0690 = False

    def __init__(self, rom):
        super().__init__(rom)
        self.set_prg8(2, -2)
        self.set_prg8(3, -1)
        self.irq_latch = 0
        self.irq_counter = 0
        self.irq_reload = False
        self.irq_enable = False

    def write_reg(self, addr, val):
        a = addr & 0xE003
        if a == 0x8000:
            self.set_prg8(0, val & 0x3F)
            if not self.tc0690:
                self.mirror_vh(val & 0x40)
        elif a == 0x8001:
            self.set_prg8(1, val & 0x3F)
        elif a == 0x8002:
            self.set_chr2(0, val)
        elif a == 0x8003:
            self.set_chr2(1, val)
        elif 0xA000 <= a <= 0xA003:
            self.set_chr1(4 + (a & 3), val)
        elif self.tc0690:
            if a == 0xC000:
                self.irq_latch = (val ^ 0xFF) & 0xFF
            elif a == 0xC001:
                self.irq_reload = True
                self.irq_counter = 0
            elif a == 0xC002:
                self.irq_enable = True
            elif a == 0xC003:
                self.irq_enable = False
                self.irq_pending = False
            elif a == 0xE000:
                self.mirror_vh(val & 0x40)

    def scanline_tick(self):
        if not self.tc0690:
            return
        MMC3.scanline_tick(self)


class TaitoTC0690(TaitoTC0190):
    tc0690 = True


class TaitoX1005(Mapper):
    """Mapper 80 (and 207 with CHR-controlled nametables)."""

    def __init__(self, rom):
        super().__init__(rom)
        self.alt = rom.header.mapper == 207
        self.nt_bits = [0, 0]
        self.internal_ram = bytearray(128)
        self.ram_ok = False
        for i in range(3):
            self.set_prg8(i, 0)
        self.set_prg8(3, -1)

    def _update_nt(self):
        if self.alt:
            p0 = self._ci[self.nt_bits[0]]
            p1 = self._ci[self.nt_bits[1]]
            self.nt = [p0, p0, p1, p1]
        else:
            self.mirroring = self._mirroring

    def cpu_read(self, addr):
        if addr >= 0x8000:
            return self.prg[self.prg_map[(addr >> 13) & 3] | (addr & 0x1FFF)]
        if addr >= 0x7F00 and self.ram_ok:
            return self.internal_ram[addr & 0x7F]
        return addr >> 8

    def cpu_write(self, addr, val):
        if 0x7EF0 <= addr <= 0x7EFF:
            r = addr & 0x0F
            if r == 0:
                self.set_chr2(0, val >> 1)
                if self.alt:
                    self.nt_bits[0] = val >> 7
                    self._update_nt()
            elif r == 1:
                self.set_chr2(1, val >> 1)
                if self.alt:
                    self.nt_bits[1] = val >> 7
                    self._update_nt()
            elif r <= 5:
                self.set_chr1(r + 2, val)
            elif r <= 7:
                if not self.alt:
                    self.mirror_vh(not (val & 1))
            elif r <= 9:
                self.ram_ok = val == 0xA3
            else:
                self.set_prg8((r - 0x0A) >> 1, val)
        elif addr >= 0x7F00 and self.ram_ok:
            self.internal_ram[addr & 0x7F] = val

    def battery_data(self):
        return bytes(self.internal_ram)

    def load_battery(self, data):
        n = min(128, len(data))
        self.internal_ram[:n] = data[:n]


class TaitoX1017(Mapper):
    def __init__(self, rom):
        super().__init__(rom)
        self.inv = False
        self.chr_regs = [0] * 6
        for i in range(3):
            self.set_prg8(i, 0)
        self.set_prg8(3, -1)
        self._update_chr()

    def _update_chr(self):
        c = self.chr_regs
        b0 = 4 if self.inv else 0
        b1 = 0 if self.inv else 4
        self.set_chr1(b0, c[0] & 0xFE)
        self.set_chr1(b0 + 1, c[0] | 1)
        self.set_chr1(b0 + 2, c[1] & 0xFE)
        self.set_chr1(b0 + 3, c[1] | 1)
        for i in range(4):
            self.set_chr1(b1 + i, c[2 + i])

    def cpu_write(self, addr, val):
        if 0x7EF0 <= addr <= 0x7EFF:
            r = addr & 0x0F
            if r <= 5:
                self.chr_regs[r] = val
                self._update_chr()
            elif r == 6:
                self.mirror_vh(not (val & 1))
                self.inv = bool(val & 2)
                self._update_chr()
            elif 0x0A <= r <= 0x0C:
                self.set_prg8(r - 0x0A, val >> 2)
        elif 0x6000 <= addr < 0x7400:
            self.prg_ram[addr & 0x1FFF] = val


class Sunsoft3(Mapper):
    needs_cpu_clock = True

    def __init__(self, rom):
        super().__init__(rom)
        self.irq_enabled = False
        self.irq_counter = 0
        self.toggle = 0
        self.set_prg16(1, -1)

    def write_reg(self, addr, val):
        base = addr & 0xF800
        if base in (0x8800, 0x9800, 0xA800, 0xB800):
            self.set_chr2((base - 0x8800) >> 12, val)
        elif base == 0xC800:
            if self.toggle == 0:
                self.irq_counter = (self.irq_counter & 0x00FF) | (val << 8)
            else:
                self.irq_counter = (self.irq_counter & 0xFF00) | val
            self.toggle ^= 1
        elif base == 0xD800:
            self.irq_enabled = bool(val & 0x10)
            self.toggle = 0
            self.irq_pending = False
        elif base == 0xE800:
            self.mirror4(val)
        elif base == 0xF800:
            self.set_prg16(0, val)

    def cpu_clock(self, cycles):
        if self.irq_enabled:
            c = self.irq_counter - cycles
            if c <= 0:
                self.irq_pending = True
                self.irq_enabled = False
                c &= 0xFFFF
            self.irq_counter = c

    def next_irq(self):
        return max(1, self.irq_counter) if self.irq_enabled else self.irq_never


class Sunsoft4(Mapper):
    def __init__(self, rom):
        super().__init__(rom)
        self.nt_regs = [0x80, 0x80]
        self.nt_rom = False
        self.mirr = 0
        self.set_prg16(1, -1)
        self._update_nt()

    def _update_nt(self):
        if not self.nt_rom:
            self.mirror4(self.mirr)
            return
        p0 = self.chr_page_copy(self.nt_regs[0])
        p1 = self.chr_page_copy(self.nt_regs[1])
        m = self.mirr
        if m == 0:
            self.nt = [p0, p1, p0, p1]
        elif m == 1:
            self.nt = [p0, p0, p1, p1]
        elif m == 2:
            self.nt = [p0] * 4
        else:
            self.nt = [p1] * 4

    def write_reg(self, addr, val):
        base = addr & 0xF000
        if base <= 0xB000:
            self.set_chr2((base - 0x8000) >> 12, val)
        elif base == 0xC000:
            self.nt_regs[0] = val | 0x80
            self._update_nt()
        elif base == 0xD000:
            self.nt_regs[1] = val | 0x80
            self._update_nt()
        elif base == 0xE000:
            self.mirr = val & 3
            self.nt_rom = bool(val & 0x10)
            self._update_nt()
        else:
            self.set_prg16(0, val & 0x0F)
            self.prg_ram_enabled = bool(val & 0x10)


_5B_VOL = tuple(0.0 if v == 0 else 0.09 * 10 ** ((v - 15) * 1.5 / 20.0)
                for v in range(16))


class FME7(Mapper):
    """Mapper 69: Sunsoft FME-7 / 5A / 5B (incl. 5B tone channels)."""
    needs_cpu_clock = True
    has_audio = True

    def __init__(self, rom):
        super().__init__(rom)
        self.cmd = 0
        self.ram_sel = False
        self.ram_en = False
        self.rom6000 = 0
        self.irq_enabled = False
        self.counter_enabled = False
        self.irq_counter = 0
        self.snd_addr = 0
        self.snd = bytearray(16)
        self.snd_timer = [1, 1, 1]
        self.snd_out = [0, 0, 0]
        self.set_prg8(3, -1)

    def cpu_read(self, addr):
        if addr >= 0x8000:
            return self.prg[self.prg_map[(addr >> 13) & 3] | (addr & 0x1FFF)]
        if addr >= 0x6000:
            if self.ram_sel:
                return self.prg_ram[addr & 0x1FFF] if self.ram_en else addr >> 8
            return self.prg[self.rom6000 | (addr & 0x1FFF)]
        return addr >> 8

    def cpu_write(self, addr, val):
        if addr >= 0x8000:
            self.write_reg(addr, val)
        elif addr >= 0x6000 and self.ram_sel and self.ram_en:
            self.prg_ram[addr & 0x1FFF] = val

    def write_reg(self, addr, val):
        base = addr & 0xE000
        if base == 0x8000:
            self.cmd = val & 0x0F
        elif base == 0xA000:
            c = self.cmd
            if c < 8:
                self.set_chr1(c, val)
            elif c == 8:
                self.ram_sel = bool(val & 0x40)
                self.ram_en = bool(val & 0x80)
                self.rom6000 = ((val & 0x3F) % self.prg_count8) << 13
            elif c <= 0x0B:
                self.set_prg8(c - 9, val & 0x3F)
            elif c == 0x0C:
                self.mirror4(val)
            elif c == 0x0D:
                self.irq_enabled = bool(val & 1)
                self.counter_enabled = bool(val & 0x80)
                self.irq_pending = False
            elif c == 0x0E:
                self.irq_counter = (self.irq_counter & 0xFF00) | val
            else:
                self.irq_counter = (self.irq_counter & 0x00FF) | (val << 8)
        elif base == 0xC000:
            self.snd_addr = val & 0x0F
        elif base == 0xE000:
            self.snd[self.snd_addr] = val

    def cpu_clock(self, cycles):
        if self.counter_enabled:
            c = self.irq_counter - cycles
            if c < 0:
                c &= 0xFFFF
                if self.irq_enabled:
                    self.irq_pending = True
            self.irq_counter = c

    def next_irq(self):
        if self.counter_enabled and self.irq_enabled:
            return self.irq_counter + 1
        return self.irq_never

    def audio_clock(self, cycles):
        s = self.snd
        for ch in range(3):
            t = self.snd_timer[ch] - cycles
            if t <= 0:
                period = ((s[ch * 2] | ((s[ch * 2 + 1] & 0x0F) << 8)) or 1) * 16
                n = 1 + (-t) // period
                t += n * period
                if n & 1:
                    self.snd_out[ch] ^= 1
            self.snd_timer[ch] = t

    def audio_output(self):
        s = self.snd
        out = 0.0
        for ch in range(3):
            if not (s[7] & (1 << ch)) and self.snd_out[ch]:
                out += _5B_VOL[s[8 + ch] & 0x0F]
        return out


# --- FFE copier boards --------------------------------------------------------

class FFE(Mapper):
    """Mappers 6 / 8 / 17 (Front Fareast Magic Card trainers dumps)."""
    needs_cpu_clock = True

    def __init__(self, rom):
        super().__init__(rom)
        h = rom.header
        self.chr = bytearray(rom.chr)
        if len(self.chr) < 32768:
            self.chr.extend(bytes(32768 - len(self.chr)))
        self.chr_count1 = len(self.chr) >> 10
        sub = h.submapper if h.is_nes2 else {6: 1, 8: 4}.get(h.mapper, 0)
        self.mode1 = (sub << 5) | (0x01 if h.mirroring == "vertical" else 0x11) | 2
        self.big = h.mapper == 17
        self.latch = 0
        last = self.prg_count8 - 1
        self.prg_regs = [last - 3, last - 2, last - 1, last]
        self.chr_regs = list(range(8))
        self.irq_enabled = False
        self.irq_counter = 0
        self._update()

    def _update(self):
        v = self.latch
        m = self.mode1 >> 5
        if self.big:
            for i in range(4):
                self.set_prg8(i, self.prg_regs[i])
            for i in range(8):
                self.set_chr1(i, self.chr_regs[i])
        else:
            if m == 0:
                self.set_prg16(0, v & 7)
                self.set_prg16(1, 7)
            elif m == 1:
                self.set_prg16(0, (v >> 2) & 15)
                self.set_prg16(1, 7)
            elif m == 2:
                self.set_prg16(0, v & 15)
                self.set_prg16(1, 15)
            elif m == 3:
                self.set_prg16(0, 15)
                self.set_prg16(1, v & 15)
            elif m == 4:
                self.set_prg32((v >> 4) & 3)
            else:
                self.set_prg32(3)
            self.set_chr8(v & 3 if m in (1, 4, 5) else (v >> 4) & 3 if m == 3
                          else v & 1 if m == 6 else 3 if m == 7 else 0)
        self.chr_writable = m < 4
        if self.mode1 & 1:
            self.mirror_vh(self.mode1 & 0x10)
        else:
            self.mirroring = ("one-screen-hi" if self.mode1 & 0x10
                              else "one-screen-lo")

    def write_low(self, addr, val):
        if 0x42FC <= addr <= 0x42FF:
            self.mode1 = (val & 0xF0) | (addr & 3)
        elif 0x43FC <= addr <= 0x43FF:
            self.latch = val
        elif addr == 0x4501:
            self.irq_enabled = False
            self.irq_pending = False
        elif addr == 0x4502:
            self.irq_counter = (self.irq_counter & 0xFF00) | val
            self.irq_pending = False
        elif addr == 0x4503:
            self.irq_counter = (self.irq_counter & 0x00FF) | (val << 8)
            self.irq_enabled = True
            self.irq_pending = False
        elif 0x4504 <= addr <= 0x4507:
            self.prg_regs[addr & 3] = val
        elif 0x4510 <= addr <= 0x4517:
            self.chr_regs[addr & 7] = val
        else:
            return
        self._update()

    def write_reg(self, addr, val):
        if self.mode1 & 2:
            self.latch = val
            self._update()

    def cpu_clock(self, cycles):
        if self.irq_enabled:
            self.irq_counter += cycles
            if self.irq_counter > 0xFFFF:
                self.irq_counter &= 0xFFFF
                self.irq_enabled = False
                self.irq_pending = True


# --- Homebrew boards ------------------------------------------------------------

class Action53(Mapper):
    """Mapper 28."""

    def __init__(self, rom):
        super().__init__(rom)
        self.ensure_chr_ram(32768)
        self.sel = 0
        self.chr_reg = 0
        self.inner = 15
        self.mode = 2 if rom.header.mirroring == "vertical" else 3
        self.outer = 63
        self._update()

    def _update(self):
        m = self.mode
        self.set_chr8(self.chr_reg)
        self.mirroring = ("one-screen-lo", "one-screen-hi",
                          "vertical", "horizontal")[m & 3]
        outer = self.outer << 1
        mask = (2 << ((m >> 4) & 3)) - 1
        if m & 8:
            banked = (outer & ~mask) | (self.inner & mask)
            if m & 4:
                self.set_prg16(0, banked)
                self.set_prg16(1, outer | 1)
            else:
                self.set_prg16(0, outer)
                self.set_prg16(1, banked)
        else:
            self.set_prg32(((outer & ~mask) | ((self.inner << 1) & mask)) >> 1)

    def write_low(self, addr, val):
        if 0x5000 <= addr < 0x6000:
            self.sel = val & 0x81

    def write_reg(self, addr, val):
        s = self.sel
        if s < 2:
            if s == 0:
                self.chr_reg = val & 3
            else:
                self.inner = val & 0x0F
            if not self.mode & 2:
                self.mode = (self.mode & 0x3E) | ((val >> 4) & 1)
        elif s == 0x80:
            self.mode = val & 0x3F
        else:
            self.outer = val & 0x3F
        self._update()


class UNROM512(Mapper):
    """Mapper 30 (UNROM 512)."""

    def __init__(self, rom):
        super().__init__(rom)
        self.ensure_chr_ram(32768)
        h = rom.header
        self.reg = 0
        # Self-flashing carts use $8000-$BFFF for flash commands.
        self.flash = h.battery
        self.one_screen = h.four_screen and h.mirroring == "horizontal"
        if h.four_screen:
            if self.one_screen:
                self.four_screen = False
                self.mirroring = "one-screen-lo"
            else:
                self._update_nt()
        self._update()

    def _update_nt(self):
        if self.four_screen:
            # The last 8K of CHR-RAM doubles as four nametables.
            base = len(self.chr) - 8192
            view = memoryview(self.chr)
            self.nt = [view[base + i * 1024:base + (i + 1) * 1024]
                       for i in range(4)]
        else:
            self.mirroring = self._mirroring

    def _update(self):
        r = self.reg
        self.set_prg16(0, r & 0x1F)
        self.set_prg16(1, -1)
        self.set_chr8((r >> 5) & 3)
        if self.one_screen:
            self.mirroring = "one-screen-hi" if r & 0x80 else "one-screen-lo"
        elif self.header.submapper == 3:
            self.mirror_vh(not (r & 0x80))

    def write_reg(self, addr, val):
        if self.flash and addr < 0xC000:
            return
        self.reg = val
        self._update()


class NSF(Mapper):
    """Mapper 31 - 4K-banked music compilation cart."""

    def __init__(self, rom):
        super().__init__(rom)
        self.banks4 = [0] * 7 + [-1]
        self._update()

    def _update(self):
        n = len(self.prg) >> 12
        self.offs4 = [(b % n) << 12 for b in self.banks4]
        for i in range(4):
            lo, hi = self.offs4[i * 2], self.offs4[i * 2 + 1]
            self.prg_pages[i] = bytearray(self.prg[lo:lo + 4096]
                                          + self.prg[hi:hi + 4096])

    def _update_prg(self):
        self._update()

    def cpu_read(self, addr):
        if addr >= 0x8000:
            return self.prg[self.offs4[(addr >> 12) & 7] | (addr & 0x0FFF)]
        return super().cpu_read(addr)

    def write_low(self, addr, val):
        if 0x5000 <= addr < 0x6000:
            self.banks4[addr & 7] = val
            self._update()


# --- Address / data latch boards ---------------------------------------------

class _AddrLatch(Mapper):
    """Discrete multicarts that decode the write address (and data)."""
    init_addr = 0x8000

    def __init__(self, rom):
        super().__init__(rom)
        self.sub = rom.header.submapper
        self.dip = 0
        self.latch(self.init_addr, 0)

    def write_reg(self, addr, val):
        self.latch(addr, val)

    def latch(self, addr, val):
        pass

    def button_reset(self):
        self.dip = (self.dip + 1) & 0x0F
        self.latch(self.init_addr, 0)

    def chr_protect(self, on):
        """Boards that switch their CHR-RAM to read-only for each game."""
        if self.rom.has_chr_ram:
            self.chr_writable = not on


class Mapper15(_AddrLatch):
    def latch(self, a, v):
        b = (v & 0x3F) << 1
        m = a & 3
        if m == 0:
            banks = (b, b + 1, b + 2, b + 3)
        elif m == 2:
            banks = ((b | (v >> 7)),) * 4
        elif m == 1:
            banks = (b, b + 1, b | 0x0E, (b | 0x0E) + 1)
        else:
            banks = (b, b + 1, b, b + 1)
        for i in range(4):
            self.set_prg8(i, banks[i])
        self.mirror_vh(v & 0x40)
        self.chr_protect(m == 3)


class Mapper27(_AddrLatch):
    """CC-21 Mi Hun Che."""

    def latch(self, a, v):
        b = (v if a == 0x8000 else a) & 1
        self.set_prg32(0)
        if len(self.chr) == 8192:
            self.set_chr4(0, b)
            self.set_chr4(1, b)
        else:
            self.set_chr8(b)
        self.mirroring = "one-screen-hi" if b else "one-screen-lo"


class Mapper58(_AddrLatch):
    def latch(self, a, v):
        if a & 0x40:
            self.set_prg16x2(a & 7)
        else:
            self.set_prg32((a >> 1) & 3)
        self.set_chr8((a >> 3) & 7)
        self.mirror_vh(a & 0x80)


class Mapper59(_AddrLatch):
    """BMC T3H53 / D1038."""

    def latch(self, a, v):
        if getattr(self, "reg", 0) & 0x200 and a != self.init_addr:
            return
        self.reg = a & 0x7FFF
        if a & 0x80:
            self.set_prg16x2((a >> 4) & 7)
        else:
            self.set_prg32((a >> 5) & 3)
        self.set_chr8(a & 7)
        self.mirror_vh(a & 8)
        self.plain_prg = not (a & 0x100)

    def cpu_read(self, addr):
        if addr >= 0x8000 and not self.plain_prg:
            return self.dip & 3
        return super().cpu_read(addr)


class Mapper61(_AddrLatch):
    def latch(self, a, v):
        if a & 0x10:
            self.set_prg16x2(((a << 1) & 0x1E) | ((a >> 5) & 1))
        else:
            self.set_prg32(a & 0x0F)
        if self.sub == 1:
            self.set_chr8(((a >> 7) & 0xFE) | ((a >> 6) & 1))
        else:
            self.set_chr8((a >> 8) & 0x7F)
        self.mirror_vh(a & 0x80)


class Mapper62(_AddrLatch):
    def latch(self, a, v):
        self.set_chr8(((a & 0x1F) << 2) | (v & 3))
        b = (a & 0x40) | ((a >> 8) & 0x3F)
        if a & 0x20:
            self.set_prg16x2(b)
        else:
            self.set_prg32(b >> 1)
        self.mirror_vh(a & 0x80)


class Mapper63(_AddrLatch):
    def latch(self, a, v):
        b = (a >> 2) & (0x7F if self.sub == 1 else 0xFF)
        if a & 2:
            self.set_prg32(b >> 1)
        else:
            self.set_prg16x2(b)
        self.plain_prg = b * 2 < self.prg_count8
        self.chr_protect(a & (0x200 if self.sub == 1 else 0x400))
        self.mirror_vh(a & 1)

    def cpu_read(self, addr):
        if addr >= 0x8000 and not self.plain_prg:
            return addr >> 8
        return super().cpu_read(addr)


class Mapper81(_AddrLatch):
    def latch(self, a, v):
        self.set_prg16(0, (a >> 2) & 3)
        self.set_prg16(1, -1)
        self.set_chr8(v & 3)


class JalecoJF19(_AddrLatch):
    """Mapper 92: JF-17 with the switchable bank at $C000."""

    def __init__(self, rom):
        self.prg_reg = 0
        self.chr_reg = 0
        super().__init__(rom)

    def latch(self, a, v):
        if v & 0x80:
            self.prg_reg = v & 0x0F
        if v & 0x40:
            self.chr_reg = v & 0x0F
        self.set_prg16(0, 0)
        self.set_prg16(1, self.prg_reg)
        self.set_chr8(self.chr_reg)


class Mapper174(_AddrLatch):
    def latch(self, a, v):
        if a & 0x80:
            self.set_prg32((a >> 5) & 3)
        else:
            self.set_prg16x2((a >> 4) & 7)
        self.set_chr8((a >> 1) & 7)
        self.mirror_vh(a & 1)


class Mapper200(_AddrLatch):
    def latch(self, a, v):
        self.set_prg16x2(a & 0xFF)
        self.set_chr8(a & 0xFF)
        self.mirror_vh(a & (4 if self.sub == 1 else 8))


class Mapper201(_AddrLatch):
    def latch(self, a, v):
        self.set_prg32(a & 0xFF)
        self.set_chr8(a & 0xFF)


class Mapper202(_AddrLatch):
    def latch(self, a, v):
        b = (a >> 1) & 7
        if (a & 1) and (b & 4):
            self.set_prg16(0, b & 6)
            self.set_prg16(1, (b & 6) | 1)
        else:
            self.set_prg16x2(b)
        self.set_chr8(b)
        self.mirror_vh(a & 1)


class Mapper204(_AddrLatch):
    init_addr = 0xFFFF

    def latch(self, a, v):
        hi = a & 6
        lo = hi if hi == 6 else hi | (a & 1)
        self.set_prg16(0, lo)
        self.set_prg16(1, hi | (1 if hi == 6 else a & 1))
        self.set_chr8(lo)
        self.mirror_vh(a & 0x10)


class Mapper212(_AddrLatch):
    def latch(self, a, v):
        if a & 0x4000:
            self.set_prg32((a >> 1) & 3)
        else:
            self.set_prg16x2(a & 7)
        self.set_chr8(a & 7)
        self.mirror_vh(a & 8)

    def cpu_read(self, addr):
        if (addr & 0xE010) == 0x6000:
            return 0x80 | (addr >> 8)
        return super().cpu_read(addr)


class Mapper213(_AddrLatch):
    def latch(self, a, v):
        b = ((a >> 1) & 0x3FFE) | (a & 1)
        if a & 8:
            self.set_prg16x2(b)
        else:
            self.set_prg32((a >> 2) & 0x1FFF)
        self.set_chr8(b)
        self.mirror_vh(a & 2)


class Mapper214(_AddrLatch):
    def latch(self, a, v):
        self.set_prg16x2((a >> 2) & 3)
        self.set_chr8(a & 3)


class Mapper216(_AddrLatch):
    """Bonza / Magic Jewelry II."""

    def latch(self, a, v):
        self.set_prg32(a & 1)
        self.set_chr8((a >> 1) & 7)

    def read_low(self, addr):
        return 0 if addr == 0x5000 else addr >> 8


class Mapper217(_AddrLatch):
    def latch(self, a, v):
        self.set_prg32((a >> 2) & 3)
        self.set_chr8(a & 0x0F)


class Mapper221(_AddrLatch):
    """NTDEC N625092."""

    def __init__(self, rom):
        self.r = [0, 0]
        super().__init__(rom)

    def latch(self, a, v):
        self.r[(a >> 14) & 1] = a
        r0, r1 = self.r
        sub1 = self.sub == 1
        b = (((r0 >> (2 if sub1 else 3)) & 0x40) | ((r0 >> 2) & 0x38) | (r1 & 7))
        if (r0 & 0x200) if sub1 else (r0 & 0x102) == 0x102:
            self.set_prg16(0, b)
            self.set_prg16(1, b | 7)
        elif r0 & 2:
            self.set_prg32(b >> 1)
        else:
            self.set_prg16x2(b)
        self.plain_prg = b * 2 < self.prg_count8
        self.chr_protect((r0 & 0x400) if sub1 else (r1 & 8))
        self.mirror_vh(r0 & 1)

    def cpu_read(self, addr):
        if 0x6000 <= addr < 0x8000:
            return self.dip
        if addr >= 0x8000 and not self.plain_prg:
            return addr >> 8
        return super().cpu_read(addr)

    def button_reset(self):
        self.r = [0, 0]
        super().button_reset()


class Mapper225(_AddrLatch):
    """Mappers 225 and 255 (52 / 64 / 72 / 110-in-1)."""

    def __init__(self, rom):
        self.nibbles = bytearray(4)
        super().__init__(rom)

    def latch(self, a, v):
        hi = (a >> 14) & 1
        if a == self.init_addr:
            hi = 0
        b = ((a >> 6) & 0x3F) | (hi << 6)
        if a & 0x1000:
            self.set_prg16x2(b)
        else:
            self.set_prg32(b >> 1)
        c = (a & 0x3F) | (hi << 6)
        if self.header.mapper == 255:
            c = (c & ~3) | (v & 3)
        self.set_chr8(c)
        self.mirror_vh(a & 0x2000)

    def read_low(self, addr):
        if 0x5800 <= addr < 0x6000:
            return self.nibbles[addr & 3]
        return addr >> 8

    def write_low(self, addr, val):
        if 0x5800 <= addr < 0x6000:
            self.nibbles[addr & 3] = val & 0x0F


class Mapper226(Mapper):
    """BMC 42/76-in-1."""

    def __init__(self, rom):
        super().__init__(rom)
        self.r = [0, 0]
        self._update()

    def _update(self):
        r0, r1 = self.r
        b = (r0 & 0x1F) | ((r0 & 0x80) >> 2) | ((r1 & 1) << 6)
        if self.prg_count8 == 192:
            # 1.5 MB carts wire the three 512 KB chips in 0-1-1-2 order.
            b = (b & 0x1F) | ((0, 1, 1, 2)[(b >> 5) & 3] << 5)
        if r0 & 0x20:
            self.set_prg16x2(b)
        else:
            self.set_prg32(b >> 1)
        self.mirror_vh(not (r0 & 0x40))
        if self.rom.has_chr_ram:
            self.chr_writable = not (r1 & 2)

    def write_reg(self, addr, val):
        self.r[addr & 1] = val
        self._update()

    def button_reset(self):
        self.r = [0, 0]
        self._update()


class Mapper227(_AddrLatch):
    def latch(self, a, v):
        s = a & 1
        b = ((a >> 2) & 0x1F) | ((a & 0x100) >> 3)
        if a & 0x80:
            if s:
                self.set_prg32(b >> 1)
            else:
                self.set_prg16x2(b)
        else:
            self.set_prg16(0, b & 0x3E if s else b)
            if a & 0x200:
                self.set_prg16(1, b | 7)
            else:
                self.set_prg16(1, b & (0x20 if self.sub == 2 and not s else 0x38))
        self.chr_protect((a & 0x80) and self.sub > 0)
        self.mirror_vh(a & 2)


class Mapper228(_AddrLatch):
    """Action 52 / Cheetahmen II."""

    def __init__(self, rom):
        self.nibbles = bytearray(4)
        super().__init__(rom)

    def latch(self, a, v):
        page = (a >> 7) & 0x3F
        if (page & 0x30) == 0x30:
            page -= 0x10            # chip 2 is not fitted
        lo = (page << 1) | ((a >> 6) & (a >> 5) & 1)
        self.set_prg16(0, lo)
        self.set_prg16(1, lo + (0 if a & 0x20 else 1))
        self.set_chr8((v & 3) | ((a & 0x0F) << 2))
        self.mirror_vh(a & 0x2000)

    def read_low(self, addr):
        if 0x5000 <= addr < 0x6000:
            return self.nibbles[addr & 3]
        return addr >> 8

    def write_low(self, addr, val):
        if 0x5000 <= addr < 0x6000:
            self.nibbles[addr & 3] = val & 0x0F


class Mapper229(_AddrLatch):
    def latch(self, a, v):
        if a & 0x1E:
            self.set_prg16x2(a & 0x1F)
        else:
            self.set_prg32(0)
        self.set_chr8(a & 0xFF)
        self.mirror_vh(a & 0x20)


class Mapper231(_AddrLatch):
    def latch(self, a, v):
        if a & 0x20:
            self.set_prg32((a >> 1) & 0x0F)
        else:
            self.set_prg16x2(a & 0x1E)
        self.mirror_vh(a & 0x80)


class Mapper235(_AddrLatch):
    """Golden Game 150/260-in-1."""

    def latch(self, a, v):
        b = ((a & 0x300) >> 3) | (a & 0x1F)
        if a & 0x800:
            self.set_prg16x2((b << 1) | ((a >> 12) & 1))
        else:
            self.set_prg32(b)
            if self.sub == 1 and (b & 0x18) == 0x18:
                self.set_prg16(1, ((b << 1) | ((a >> 12) & 1)) & ~7)
        self.plain_prg = b * 4 < self.prg_count8
        if a & 0x400:
            self.mirroring = "one-screen-lo"
        else:
            self.mirror_vh(a & 0x2000)

    def cpu_read(self, addr):
        if addr >= 0x8000 and not self.plain_prg:
            return addr >> 8
        return super().cpu_read(addr)


class Mapper239(_AddrLatch):
    def latch(self, a, v):
        if a & 4:
            self.set_prg32((a & 0x7FFF) >> 1)
        else:
            self.set_prg16x2(a & 0x7FFF)
        self.set_chr8(a & 0x7FFF)
        self.mirror_vh(a & 0x10)


class Mapper242(_AddrLatch):
    def latch(self, a, v):
        size = self.prg_count8 << 13
        b = (a >> 2) & 0x1F
        if size & 0x20000 and size > 0x20000 and not (a & 0x600):
            b = (b & 7) | 0x20
        if a & 0x80:
            if a & 1:
                self.set_prg32(b >> 1)
            else:
                self.set_prg16x2(b)
        else:
            self.set_prg16(0, b)
            self.set_prg16(1, (b | 7) if a & 0x200 else (b & ~7))
        self.chr_protect((a & 0x80) and self.sub > 0)
        self.mirror_vh(a & 2)


# --- Small register boards ----------------------------------------------------

class _DataLatch(Mapper):
    """One 8-bit latch somewhere in the cartridge space."""
    lo, hi = 0x8000, 0xFFFF
    init = 0

    def __init__(self, rom):
        super().__init__(rom)
        self.sub = rom.header.submapper
        self.latch(self.init)

    def cpu_write(self, addr, val):
        if self.lo <= addr <= self.hi:
            self.latch(val)
        elif 0x6000 <= addr < 0x8000:
            super().cpu_write(addr, val)

    def latch(self, v):
        pass


class Mapper29(_DataLatch):
    """Sealie RET-CUFROM (Glider)."""

    def __init__(self, rom):
        self.ensure_ram = 32768
        super().__init__(rom)

    def latch(self, v):
        self.ensure_chr_ram(self.ensure_ram)
        self.set_prg16(0, (v >> 2) & 7)
        self.set_prg16(1, -1)
        self.set_chr8(v & 3)


class Mapper38(_DataLatch):
    lo, hi = 0x7000, 0x7FFF

    def latch(self, v):
        self.set_prg32(v & 3)
        self.set_chr8((v >> 2) & 3)


class Mapper101(_DataLatch):
    lo, hi = 0x6000, 0x7FFF

    def latch(self, v):
        self.set_prg32(0)
        self.set_chr8(v)


class Mapper107(_DataLatch):
    init = 0xFF

    def latch(self, v):
        self.set_prg32((v >> 1) & 3)
        self.set_chr8(v & 7)


class Mapper144(_DataLatch):
    """AGCI 50282 (Death Race): the ROM always wins D0 of the bus fight."""

    def cpu_write(self, addr, val):
        if addr >= 0x8000:
            val = self.cpu_read(addr) & (val | 1)
        super().cpu_write(addr, val)

    def latch(self, v):
        self.set_prg32(v & 0x0F)
        self.set_chr8(v >> 4)


class Mapper177(_DataLatch):
    def latch(self, v):
        self.set_prg32(v & 0x1F)
        self.mirror_vh(v & 0x20)


class Mapper181(_DataLatch):
    """Seicross (alternate dump): CHR is enabled while D0 is clear."""

    def latch(self, v):
        self.chr_on = not (v & 1)
        self.set_prg16(1, -1)

    def ppu_read(self, addr):
        if not self.chr_on:
            return 0xFF
        return self.chr[self.chr_map[addr >> 10] | (addr & 0x3FF)]


class Mapper203(_DataLatch):
    def latch(self, v):
        self.set_prg16x2((v >> 2) & 3)
        self.set_chr8(v & 3)


class Mapper240(_DataLatch):
    lo, hi = 0x4020, 0x5FFF

    def latch(self, v):
        self.set_prg32(v >> 4)
        self.set_chr8(v & 0x0F)


class Mapper241(_DataLatch):
    def latch(self, v):
        self.set_prg32(v | 8 if v & 0x80 else v)


class Mapper244(_DataLatch):
    _PRG = ((0, 1, 2, 3), (3, 2, 1, 0), (0, 2, 1, 3), (3, 1, 2, 0))
    _CHR = ((0, 1, 2, 3, 4, 5, 6, 7), (0, 2, 1, 3, 4, 6, 5, 7),
            (0, 1, 4, 5, 2, 3, 6, 7), (0, 4, 1, 5, 2, 6, 3, 7),
            (0, 4, 2, 6, 1, 5, 3, 7), (0, 2, 4, 6, 1, 3, 5, 7),
            (7, 6, 5, 4, 3, 2, 1, 0), (7, 6, 5, 4, 3, 2, 1, 0))

    def latch(self, v):
        if v & 8:
            self.set_chr8(self._CHR[(v >> 4) & 7][v & 7])
        else:
            self.set_prg32(self._PRG[(v >> 4) & 3][v & 3])


class _SachenLatch(Mapper):
    """Sachen SA-xxx boards decoded at $4100 ($5FFF)."""

    def write_low(self, addr, val):
        if addr & 0x100:
            self.latch(val)

    def latch(self, v):
        pass


class SA72008(_SachenLatch):
    def latch(self, v):
        self.set_prg32((v >> 2) & 1)
        self.set_chr8(v & 3)


class SA72007(_SachenLatch):
    def latch(self, v):
        self.set_chr8(v >> 7)


class SA0036(_DataLatch):
    def latch(self, v):
        self.set_prg32(0)
        self.set_chr8(v >> 7)


class SA0037(_DataLatch):
    def latch(self, v):
        self.set_prg32((v >> 3) & 1)
        self.set_chr8(v & 7)


class SA009(_SachenLatch):
    def latch(self, v):
        self.set_chr8(v & 1)


class TCA01(Mapper):
    """Mapper 143: NROM with an address-based protection read."""

    def read_low(self, addr):
        if (addr & 0x4100) == 0x4100:
            return ((addr >> 8) & 0xC0) | (~addr & 0x3F)
        return addr >> 8


class Sachen8259(Mapper):
    """Mappers 137 (D), 138 (B), 139 (C) and 141 (A)."""

    def __init__(self, rom):
        super().__init__(rom)
        self.kind = {137: 3, 138: 1, 139: 2, 141: 0}[rom.header.mapper]
        self.cmd = 0
        self.r = [0] * 8
        self._update()

    def _update(self):
        r = self.r
        kind = self.kind
        simple = r[7] & 1
        self.set_prg32(r[5] & 7)
        if not self.rom.has_chr_ram:
            if kind == 3:
                hi = (0, (r[4] & 1) << 4, (r[4] & 2) << 3,
                      ((r[4] & 4) << 2) | ((r[6] & 1) << 3))
                for x in range(4):
                    self.set_chr1(x, (r[0 if simple else x] & 7) | hi[x])
                self.set_chr4(1, -1)
            else:
                for x in range(4):
                    b = (r[0 if simple else x] & 7) | ((r[4] & 7) << 3)
                    if kind == 0:
                        b = (b << 1) | (x & 1)
                    elif kind == 2:
                        b = (b << 2) | x
                    self.set_chr2(x, b)
        d = kind == 3
        m = (r[7] >> 1) & 3
        if simple or m == 0:
            self.mirror_vh(d)
        elif m == 1:
            self.mirror_vh(not d)
        elif m == 2:
            self.set_nt(0, 1, 1, 1)
        else:
            self.mirroring = "one-screen-lo"

    def cpu_write(self, addr, val):
        if 0x4100 <= addr < 0x8000:
            a = addr & 0x4101
            if a == 0x4100:
                self.cmd = val
            elif a == 0x4101:
                self.r[self.cmd & 7] = val
                self._update()


class Sachen374N(Mapper):
    """Mappers 150 (SA-015/630) and 243 (SA-020A)."""

    def __init__(self, rom):
        super().__init__(rom)
        self.m150 = rom.header.mapper == 150
        self.cmd = 0
        self.dip = 0
        self.r = [0] * 8
        self._update()

    def _update(self):
        r = self.r
        if self.m150:
            c = (r[6] & 3) | ((r[4] << 2) & 4) | ((r[2] & 1) << 3)
            self.set_prg32(r[5] & 3)
        else:
            c = (r[2] & 1) | ((r[4] << 1) & 2) | (r[6] << 2)
            self.set_prg32((r[2] & 1) | r[5])
        self.set_chr8(c)
        m = (r[7] >> 1) & 3
        if m == 0:
            self.set_nt(0, 0, 0, 1)
        elif m == 3:
            self.mirroring = "one-screen-hi"
        else:
            self.mirror_vh(m == 1)

    def cpu_read(self, addr):
        if self.m150 and addr < 0x8000 and (addr & 0xC101) == 0x4101:
            keep = 0x03 if self.dip else 0x07
            return (self.r[self.cmd] & keep) | ((addr >> 8) & ~keep & 0xFF)
        return super().cpu_read(addr)

    def cpu_write(self, addr, val):
        if 0x4100 <= addr < 0x8000:
            if self.dip:
                val |= 4
            a = addr & 0xC101
            if a == 0x4100:
                self.cmd = val & 7
            elif a == 0x4101:
                self.r[self.cmd] = val & 7
                self._update()

    def button_reset(self):
        self.dip ^= 1
        self.r = [0] * 8
        self._update()


class TXCChip(Mapper):
    """TXC 05-00002 / JV001 scrambler: mappers 36, 132, 136, 147, 172, 173."""

    def __init__(self, rom):
        super().__init__(rom)
        self.num = rom.header.mapper
        self.jv001 = self.num in (136, 147, 172)
        self.acc = self.inverter = self.staging = self.out = 0
        self.increase = False
        self.mask = 0x0F if self.jv001 else 0x07
        self.invert = 0xFF if self.jv001 else 0
        self.y = False
        self.creg = 0
        self._update()

    @staticmethod
    def _flip6(v):
        """D0-D5 are wired to the chip in reverse order on mapper 172."""
        out = 0
        for i in range(6):
            if v & (1 << i):
                out |= 0x20 >> i
        return out

    def _update(self):
        o, n = self.out, self.num
        if n == 36:
            self.set_prg32(o & 3)
            self.set_chr8(self.creg & 0x0F)
        elif n == 132:
            self.set_prg32((o >> 2) & 1)
            self.set_chr8(o & 3)
        elif n == 173:
            self.set_prg32(0)
            self.set_chr8(((o & 1) | (2 if self.y else 0) | ((o & 2) << 1))
                          if len(self.chr) > 8192 else 0)
        elif n == 136:
            self.set_prg32((o >> 4) & 1)
            self.set_chr8(o & 7)
        elif n == 147:
            self.set_prg32(((o >> 4) & 2) | (o & 1))
            self.set_chr8((o >> 1) & 0x0F)
        else:
            self.set_prg32(0)
            self.set_chr8(o)
            self.mirror_vh(not self.invert)

    def _chip_read(self):
        v = ((self.acc & self.mask)
             | ((self.inverter ^ self.invert) & ~self.mask & 0xFF))
        self.y = not self.invert or bool(v & 0x10)
        self._update()
        return v

    def _chip_write(self, addr, v):
        if addr & 0x8000:
            if self.jv001:
                self.out = (self.acc & 0x0F) | (self.inverter & 0xF0)
            else:
                self.out = (self.acc & 0x0F) | ((self.inverter << 1) & 0x10)
        else:
            a = addr & 0x103
            if a == 0x100:
                if self.increase:
                    self.acc = (self.acc + 1) & 0xFF
                else:
                    self.acc = ((self.acc & ~self.mask)
                                | ((self.staging ^ self.invert) & self.mask))
            elif a == 0x101:
                self.invert = 0xFF if v & 1 else 0
            elif a == 0x102:
                self.staging = v & self.mask
                self.inverter = v & ~self.mask & 0xFF
            elif a == 0x103:
                self.increase = bool(v & 1)
        self.y = not self.invert or bool(v & 0x10)
        self._update()

    def cpu_read(self, addr):
        if 0x4100 <= addr < 0x6000 and addr & 0x100:
            bus = addr >> 8
            v = self._chip_read()
            n = self.num
            if n == 36:
                return (bus & 0xCF) | ((v << 4) & 0x30)
            if n in (132, 173):
                return (bus & 0xF0) | (v & 0x0F)
            if n == 136:
                return (bus & 0xC0) | (v & 0x3F)
            if n == 147:
                return ((v << 2) & 0xFC) | (v >> 6)
            return (bus & 0xC0) | self._flip6(v)
        return super().cpu_read(addr)

    def cpu_write(self, addr, val):
        if addr < 0x4100:
            return
        n = self.num
        if n == 36:
            if (addr & 0xF200) == 0x4200:
                self.creg = val
            v = (val >> 4) & 3
        elif n in (132, 173):
            v = val & 0x0F
        elif n == 136:
            v = val & 0x3F
        elif n == 147:
            v = ((val >> 2) & 0x3F) | ((val << 6) & 0xC0)
        else:
            v = self._flip6(val)
        self._chip_write(addr, v)


# --- FDS-to-cartridge conversions ---------------------------------------------

class Mapper40(Mapper):
    """SMB2J conversion (NTDEC 2722)."""
    needs_cpu_clock = True

    def __init__(self, rom):
        super().__init__(rom)
        self.reg = 0
        self.outer = 0
        self.irq_on = False
        self.count = 0
        self._update()

    def _update(self):
        o = self.outer
        if o & 8:
            if o & 0x10:
                self.set_prg32(2 | (o >> 6))
            else:
                self.set_prg16x2(4 | (o >> 5))
        else:
            self.set_prg6(6)
            for i, b in enumerate((4, 5, self.reg, 7)):
                self.set_prg8(i, b)
        self.set_chr8(o >> 1)
        if self.header.submapper == 1:
            self.mirror_vh(o & 1)

    def write_reg(self, addr, val):
        r = addr & 0xE000
        if r == 0x8000:
            self.irq_on = False
            self.count = 0
            self.irq_pending = False
        elif r == 0xA000:
            self.irq_on = True
        elif r == 0xC000:
            if self.header.submapper == 1:
                self.outer = addr & 0xFF
                self._update()
        else:
            self.reg = val & 7
            self._update()

    def cpu_clock(self, cycles):
        if self.irq_on:
            self.count += cycles
            if self.count >= 4096:
                self.irq_on = False
                self.irq_pending = True


class Mapper42(Mapper):
    """Ai Senshi Nicol / Mario Baby / Bio Miracle conversions."""
    needs_cpu_clock = True

    def __init__(self, rom):
        super().__init__(rom)
        self.irq_on = False
        self.count = 0
        self.set_prg32(-1)
        self.set_prg6(0)

    def cpu_write(self, addr, val):
        if addr < 0x8000:
            return
        r = addr & 0xE003
        if r == 0x8000:
            self.set_chr8(val)
        elif r == 0xE000:
            self.set_prg6(val & 0x0F)
        elif r == 0xE001:
            self.mirror_vh(val & 8)
        elif r == 0xE002:
            self.irq_on = bool(val & 2)
            if not self.irq_on:
                self.count = 0
            self.irq_pending = False

    def cpu_clock(self, cycles):
        if self.irq_on:
            self.count = (self.count + cycles) & 0x7FFF
            self.irq_pending = self.count >= 24576


class Mapper43(Mapper):
    """SMB2J conversion (TONY-I / YS-612)."""
    needs_cpu_clock = True
    _BANKS = (4, 3, 5, 3, 6, 3, 7, 3)

    def __init__(self, rom):
        super().__init__(rom)
        self.reg = 0
        self.swap = 0
        self.irq_on = False
        self.count = 0
        self._update()

    def _update(self):
        self.set_prg6(0 if self.swap else 2)
        for i, b in enumerate((1, 0, self.reg, 8 if self.swap else 9)):
            self.set_prg8(i, b)

    def read_low(self, addr):
        if addr >= 0x5000:
            off = (16 << 12) | (addr & 0x0FFF)
            return self.prg[off % len(self.prg)]
        return addr >> 8

    def cpu_write(self, addr, val):
        r = addr & 0xF1FF
        if r == 0x4022:
            self.reg = self._BANKS[val & 7]
            self._update()
        elif r == 0x4120:
            self.swap = val & 1
            self._update()
        elif r in (0x4122, 0x8122):
            self.irq_on = bool(val & 1)
            self.irq_pending = False
            self.count = 0

    def cpu_clock(self, cycles):
        if self.irq_on:
            self.count += cycles
            if self.count >= 4096:
                self.irq_on = False
                self.irq_pending = True


class Mapper50(Mapper):
    """SMB2J conversion (N-32)."""
    needs_cpu_clock = True

    def __init__(self, rom):
        super().__init__(rom)
        self.irq_on = False
        self.count = 0
        self.set_prg6(0x0F)
        for i, b in enumerate((8, 9, 0, 0x0B)):
            self.set_prg8(i, b)

    def write_low(self, addr, val):
        r = addr & 0xD160
        if r == 0x4120:
            self.irq_on = bool(val & 1)
            if not self.irq_on:
                self.count = 0
            self.irq_pending = False
        elif r == 0x4020:
            self.set_prg8(2, (val & 8) | ((val & 1) << 2) | ((val & 6) >> 1))

    def cpu_clock(self, cycles):
        if self.irq_on:
            self.count += cycles
            if self.count >= 4096:
                self.irq_on = False
                self.irq_pending = True


class KS202(Mapper):
    """Kaiser KS202 (mapper 56, SMB3 conversion) and KS7032 (mapper 142)."""
    needs_cpu_clock = True

    def __init__(self, rom):
        super().__init__(rom)
        self.smb3 = rom.header.mapper == 56
        self.r = [0] * 4
        self.hi = [0x10] * 4
        self.cmd = 0
        self.irq_on = False
        self.irq_latch = 0
        self.count = 0
        self._update()

    def _update(self):
        r = self.r
        if self.smb3:
            for i in range(3):
                self.set_prg8(i, (r[i] & 0x0F) | self.hi[i])
            self.set_prg8(3, 0x0F | self.hi[3])
        else:
            for i in range(3):
                self.set_prg8(i, r[i])
            self.set_prg8(3, -1)
            self.set_prg6(r[3])

    def write_reg(self, addr, val):
        base = addr & 0xF000
        if base <= 0xB000:
            shift = (base - 0x8000) >> 10
            self.irq_latch = ((self.irq_latch & ~(0xF << shift))
                              | ((val & 0x0F) << shift))
        elif base == 0xC000:
            self.irq_on = bool(val & 0x0F)
            if self.irq_on:
                self.count = self.irq_latch
            self.irq_pending = False
        elif base == 0xD000:
            self.irq_pending = False
        elif base == 0xE000:
            self.cmd = val & 7
        else:
            b = (self.cmd - 1) & 7
            if b < 3:
                self.r[b] = val & 0x0F
            elif b == 3:
                self.r[3] = val
            if self.smb3:
                sel = addr & 0xFC00
                if sel == 0xF000:
                    self.hi[addr & 3] = val & 0x10
                elif sel == 0xF800:
                    self.mirror_vh(not (val & 1))
                elif sel == 0xFC00:
                    self.set_chr1(addr & 7, val)
            self._update()

    def cpu_clock(self, cycles):
        if self.irq_on:
            self.count += cycles
            if self.count >= 0xFFFF:
                self.count = self.irq_latch
                self.irq_pending = True


class Mapper103(Mapper):
    """Doki Doki Panic conversion: 16K of RAM banked over the ROM."""
    plain_prg = False

    def __init__(self, rom):
        super().__init__(rom)
        if len(self.prg_ram) < 16384:
            self.prg_ram.extend(bytes(16384 - len(self.prg_ram)))
        self.rom_mode = False
        self.bank = 0
        for i in range(4):
            self.set_prg8(i, 0x0C + i)

    def cpu_read(self, addr):
        if not self.rom_mode:
            if 0x6000 <= addr < 0x8000:
                return self.prg_ram[addr & 0x1FFF]
            if 0xB800 <= addr < 0xD800:
                return self.prg_ram[0x2000 + addr - 0xB800]
        elif 0x6000 <= addr < 0x8000:
            return self.prg[((self.bank % self.prg_count8) << 13)
                            | (addr & 0x1FFF)]
        return super().cpu_read(addr)

    def cpu_write(self, addr, val):
        if 0x6000 <= addr < 0x8000:
            self.prg_ram[addr & 0x1FFF] = val
        elif 0xB800 <= addr < 0xD800:
            self.prg_ram[0x2000 + addr - 0xB800] = val
        elif 0x8000 <= addr < 0x9000:
            self.bank = val & 0x0F
        elif 0xE000 <= addr < 0xF000:
            self.mirror_vh(val & 8)
        elif addr >= 0xF000:
            self.rom_mode = bool(val & 0x10)


class Mapper106(Mapper):
    """SMB3 pirate board (890418)."""
    needs_cpu_clock = True

    def __init__(self, rom):
        super().__init__(rom)
        self.irq_on = False
        self.count = 0
        for i in range(4):
            self.set_prg8(i, 0x1F)

    def write_reg(self, addr, val):
        r = addr & 0x0F
        if r < 4:
            self.set_chr1(r, (val | 1) if r & 1 else (val & 0xFE))
        elif r < 8:
            self.set_chr1(r, val)
        elif r < 12:
            self.set_prg8(r - 8, (val & 0x1F) if r in (9, 10)
                          else (val & 0x0F) | 0x10)
        elif r == 12:
            self.mirror_vh(val & 1)
        elif r == 13:
            self.irq_on = False
            self.count = 0
            self.irq_pending = False
        elif r == 14:
            self.count = (self.count & 0xFF00) | val
        else:
            self.count = (self.count & 0x00FF) | (val << 8)
            self.irq_on = True

    def cpu_clock(self, cycles):
        if self.irq_on:
            self.count += cycles
            if self.count > 0xFFFF:
                self.irq_on = False
                self.irq_pending = True


class Mapper108(Mapper):
    """Bubble Bobble and other DH-08 / BB FDS conversions."""

    def __init__(self, rom):
        super().__init__(rom)
        kind = rom.header.submapper
        if not 1 <= kind <= 4:
            if rom.has_chr_ram:
                kind = 3 if rom.header.mirroring == "vertical" else 1
            else:
                kind = 2 if len(self.chr) > 16384 else 4
        self.kind = kind
        self.set_prg32(-1)
        self.set_prg6(-1 if kind == 4 else 0)

    def write_reg(self, addr, val):
        if addr < {1: 0xF000, 2: 0xE000}.get(self.kind, 0x8000):
            return
        if self.kind != 4:
            self.set_prg6(val)
        if not self.kind & 1:
            self.set_chr8(val)


class Mapper120(Mapper):
    """Tobidase Daisakusen conversion."""

    def __init__(self, rom):
        super().__init__(rom)
        self.set_prg32(2)
        self.set_prg6(0)

    def write_low(self, addr, val):
        if addr == 0x41FF:
            self.set_prg6(val & 7)


class Mapper125(Mapper):
    """Whirlwind Manu LH32 (Monty no Doki Doki Daidassou)."""
    plain_prg = False

    def __init__(self, rom):
        super().__init__(rom)
        self.set_prg32(-1)
        self.set_prg6(0)

    def cpu_read(self, addr):
        if 0xC000 <= addr < 0xE000:
            return self.prg_ram[addr & 0x1FFF]
        return super().cpu_read(addr)

    def cpu_write(self, addr, val):
        if 0x6000 <= addr < 0x8000:
            self.set_prg6(val)
        elif 0xC000 <= addr < 0xE000:
            self.prg_ram[addr & 0x1FFF] = val


# --- Assorted unlicensed boards -------------------------------------------------

class Mapper41(Mapper):
    """Caltron 6-in-1."""

    def __init__(self, rom):
        super().__init__(rom)
        self.reg = 0
        self.chr_reg = 0

    def cpu_write(self, addr, val):
        if 0x6000 <= addr < 0x6800:
            self.reg = addr & 0xFF
            self.chr_reg = (self.chr_reg & 3) | ((addr >> 1) & 0x0C)
            self.set_prg32(addr & 7)
            self.mirror_vh(addr & 0x20)
        elif addr >= 0x8000 and self.reg & 4:
            self.chr_reg = (self.chr_reg & 0x0C) | (addr & 3)
        self.set_chr8(self.chr_reg)


class Mapper46(Mapper):
    """Rumblestation 15-in-1."""

    def __init__(self, rom):
        super().__init__(rom)
        self.r = [0, 0]

    def cpu_write(self, addr, val):
        if addr < 0x6000:
            return
        self.r[addr >> 15] = val
        r0, r1 = self.r
        self.set_prg32((r1 & 1) | ((r0 & 0x0F) << 1))
        self.set_chr8(((r1 >> 4) & 7) | ((r0 & 0xF0) >> 1))

    def button_reset(self):
        self.cpu_write(0x6000, 0)
        self.cpu_write(0x8000, 0)


class Mapper51(Mapper):
    """11-in-1 Ball Games."""

    def __init__(self, rom):
        super().__init__(rom)
        self.bank = 0
        self.mode = 2
        self._update()

    def _update(self):
        b, m = self.bank, self.mode
        if m & 2:
            self.set_prg6(((b & 7) << 2) | 0x23)
            self.set_prg32(b)
            self.mirror_vh(m & 0x10)
        else:
            self.set_prg6(((b & 4) << 2) | 0x2F)
            self.set_prg16(0, (b << 1) | (m >> 4))
            self.set_prg16(1, ((b & 0x0C) << 1) | 7)
            self.mirroring = self.header.mirroring

    def cpu_write(self, addr, val):
        if addr < 0x6000:
            return
        if addr < 0x8000:
            self.mode = val & 0x12
        else:
            self.bank = val & 0x0F
            if addr & 0x4000:
                self.mode = (self.mode & 2) | (val & 0x10)
        self._update()

    def button_reset(self):
        self.bank = 0
        self.mode = 2
        self._update()


class Mapper53(Mapper):
    """Supervision 16-in-1 (EPROM first, then the 2 MB mask ROM)."""

    def __init__(self, rom):
        super().__init__(rom)
        self.r = [0, 0]
        self._update()

    def _update(self):
        r0, r1 = self.r
        self.set_prg6((((r0 & 0x0F) << 4) | 0x0F) + 4)
        if r0 & 0x10:
            self.set_prg16(0, (((r0 & 0x0F) << 3) | (r1 & 7)) + 2)
            self.set_prg16(1, (((r0 & 0x0F) << 3) | 7) + 2)
        else:
            self.set_prg32(0)
        self.mirror_vh(r0 & 0x20)

    def cpu_write(self, addr, val):
        if addr < 0x6000:
            return
        if addr >= 0x8000:
            self.r[1] = val
        elif not self.r[0] & 0x10:
            self.r[0] = val
        self._update()

    def button_reset(self):
        self.r = [0, 0]
        self._update()


class Mapper57(Mapper):
    def __init__(self, rom):
        super().__init__(rom)
        self.r = [0, 0]
        self.dip = 1
        self._update()

    def _update(self):
        r0, r1 = self.r
        if r1 & 0x10:
            self.set_prg32((r1 >> 6) & 3)
        else:
            self.set_prg16x2((r1 >> 5) & 7)
        self.mirror_vh(r1 & 8)
        self.set_chr8(((r0 & 0x40) >> 3) | (r1 & 4)
                      | ((r1 if r0 & 0x80 else r0) & 3))

    def cpu_read(self, addr):
        if addr == 0x6000:
            return self.dip
        return super().cpu_read(addr)

    def write_reg(self, addr, val):
        self.r[(addr >> 11) & 1] = val
        self._update()

    def button_reset(self):
        self.r = [0, 0]
        self.dip = (self.dip + 1) & 3
        self._update()


class Mapper60(Mapper):
    """Reset-based NROM-128 4-in-1."""

    def __init__(self, rom):
        super().__init__(rom)
        self.game = 0
        self.set_prg16x2(0)

    def button_reset(self):
        self.game = (self.game + 1) & 3
        self.set_prg16x2(self.game)
        self.set_chr8(self.game)


class YokoVRC(Mapper):
    """Mapper 83 (Cony / Yoko)."""
    needs_cpu_clock = True

    def __init__(self, rom):
        super().__init__(rom)
        h = rom.header
        sub = h.submapper
        if not h.is_nes2:
            sub = (1 if len(self.chr) == 0x80000 else
                   2 if len(self.prg) == 0x100000 else
                   3 if len(self.prg) == 0x80000 else 0)
        self.sub = sub
        if sub == 2 and len(self.prg_ram) < 32768:
            self.prg_ram.extend(bytes(32768 - len(self.prg_ram)))
        self.r = [0] * 16
        self.scratch = bytearray(4)
        self.count = 0
        self.irq_on = False
        self.by_line = False
        self.dip = 1
        self._update()

    def _update(self):
        r = self.r
        m = 0x0F if self.sub == 3 else 0x1F
        base = (r[0] << 1) & ~m
        mode = r[1] & 0x18
        if mode == 0:
            self.set_prg16(0, r[0])
            self.set_prg16(1, r[0] | (m >> 1))
        elif mode == 8:
            self.set_prg16x2(r[0])
        else:
            for i in range(3):
                self.set_prg8(i, base | (r[4 + i] & m))
            self.set_prg8(3, base | m)
        self.set_prg6(base | (r[7] & m))
        c = r[8:]
        if self.sub == 1:
            for i, n in enumerate((0, 1, 6, 7)):
                self.set_chr2(i, c[n])
        else:
            hi = ((r[0] << {2: 4, 3: 2}[self.sub]) & ~0xFF) if self.sub > 1 else 0
            for i in range(8):
                self.set_chr1(i, hi | c[i])
        self.mirror4(r[1])

    def cpu_read(self, addr):
        if 0x6000 <= addr < 0x8000:
            if self.sub == 2:
                return self.prg_ram[((self.r[0] >> 6) << 13) | (addr & 0x1FFF)]
            if not self.r[1] & 0x20:
                return addr >> 8
        elif 0x5000 <= addr < 0x6000:
            return self.scratch[addr & 3] if addr & 0x100 else self.dip
        return super().cpu_read(addr)

    def cpu_write(self, addr, val):
        if addr >= 0x8000:
            self.write_reg(addr, val)
        elif addr >= 0x6000:
            if self.sub == 2:
                self.prg_ram[((self.r[0] >> 6) << 13) | (addr & 0x1FFF)] = val
        elif addr >= 0x5000:
            self.scratch[addr & 3] = val

    def write_reg(self, addr, val):
        a = addr & 0x318
        if a < 0x200:
            self.r[(addr >> 8) & 1] = val
            self._update()
        elif a < 0x300:
            if addr & 1:
                self.count = (self.count & 0x00FF) | (val << 8)
                self.irq_on = bool(self.r[1] & 0x80)
            else:
                self.count = (self.count & 0xFF00) | val
                self.irq_pending = False
        elif a < 0x310:
            self.r[4 | (addr & 3)] = val
            self._update()
        elif a < 0x318:
            self.r[8 | (addr & 7)] = val
            self._update()
        else:
            self.by_line = bool(val & 0x40)

    def _count(self, n):
        if not self.irq_on or not self.count:
            return
        if self.r[1] & 0x40:
            self.count -= n
            hit = self.count <= 0
        else:
            self.count += n
            hit = self.count > 0xFFFF
        if hit:
            self.count = 0
            self.irq_on = False
            self.irq_pending = True

    def cpu_clock(self, cycles):
        if not self.by_line:
            self._count(cycles)

    def scanline_tick(self):
        if self.by_line:
            self._count(8)


class Mapper91(Mapper):
    """JY830623C / EJ-006-1."""
    needs_cpu_clock = True

    def __init__(self, rom):
        super().__init__(rom)
        self.sub1 = rom.header.submapper == 1
        self.p = [0, 0]
        self.c = [0] * 4
        self.outer = 0
        self.irq_on = False
        self.count = 0
        self.irq_latch = 0
        self._update()

    def _update(self):
        hi = (self.outer & 6) << 3
        for i, b in enumerate((self.p[0], self.p[1], 0x0E, 0x0F)):
            self.set_prg8(i, b | hi)
        for i in range(4):
            self.set_chr2(i, self.c[i] | ((self.outer & 1) << 8))
        if self.sub1:
            self.set_prg16(1, -1)

    def cpu_write(self, addr, val):
        if addr < 0x6000:
            return
        if addr < 0x7000:
            r = addr & 7
            if r < 4:
                self.c[r] = val
                self._update()
            elif r < 6:
                if self.sub1:
                    self.mirror_vh(not (r & 1))
            elif r == 6:
                self.irq_latch = (self.irq_latch & 0xFF00) | val
            else:
                self.irq_latch = (self.irq_latch & 0x00FF) | (val << 8)
        elif addr < 0x8000:
            r = addr & (7 if self.sub1 else 3)
            if r < 2:
                self.p[r] = val
                self._update()
            elif r in (2, 6):
                self.irq_on = False
                self.count = 0
                self.irq_pending = False
            elif r in (3, 7):
                self.irq_on = True
                self.count = self.irq_latch * 4 if self.sub1 else self.count
                self.irq_pending = False
        elif addr < 0xA000 and not self.sub1:
            self.outer = addr & 7
            self._update()

    def cpu_clock(self, cycles):
        if self.sub1 and self.irq_on:
            self.count -= cycles * 5
            if self.count <= 0:
                self.irq_on = False
                self.irq_pending = True

    def scanline_tick(self):
        if not self.sub1 and self.irq_on and self.count < 8:
            self.count += 1
            if self.count == 8:
                self.irq_pending = True


class Mapper96(Mapper):
    """Bandai Oeka Kids: CHR-RAM bank follows the nametable fetch address."""

    def __init__(self, rom):
        super().__init__(rom)
        self.ensure_chr_ram(32768)
        self.reg = 0
        self.ppu_latch = 0
        self.mirroring = "one-screen-lo"
        self._update()

    def _update(self):
        self.set_prg32(self.reg & 3)
        self.set_chr4(0, (self.reg & 4) | self.ppu_latch)
        self.set_chr4(1, (self.reg & 4) | 3)

    def write_reg(self, addr, val):
        self.reg = val
        self._update()

    def nt_fetch(self, v):
        """The renderer reports each nametable fetch address."""
        q = (v >> 8) & 3
        if q != self.ppu_latch:
            self.ppu_latch = q
            self._update()


class VsSystem(Mapper):
    """Mapper 99: Vs. UniSystem, CHR / PRG bank on $4016 D2."""

    def __init__(self, rom):
        super().__init__(rom)
        self.set_prg32(0)

    def strobe_write(self, val):
        b = (val >> 2) & 1
        self.set_chr8(b)
        self.set_prg8(0, b << 2 if self.prg_count8 > 4 else 0)


class Mapper104(Mapper):
    """Camerica Golden Five."""

    def __init__(self, rom):
        super().__init__(rom)
        self.outer = 0
        self.inner = 0
        self._update()

    def _update(self):
        self.set_prg16(0, self.outer | self.inner)
        self.set_prg16(1, self.outer | 0x0F)

    def write_reg(self, addr, val):
        if addr < 0xA000:
            if val & 8:
                self.outer = (val & 7) << 4
        elif addr >= 0xC000:
            self.inner = val & 0x0F
        self._update()


class NESEvent(MMC1):
    """Mapper 105: Nintendo World Championships 1990."""
    needs_cpu_clock = True
    DIP = 0x20000000 | (4 << 25)        # stock setting: about 6:14 of play

    def __init__(self, rom):
        self.count = 0
        super().__init__(rom)

    def _update(self):
        super()._update()
        r = self.chr0
        self.set_chr8(0)
        if r & 0x10:
            self.count = 0
            self.irq_pending = False
        if not r & 8:
            self.set_prg32((r >> 1) & 3)
            return
        b = self.prg_bank & 7
        mode = (self.control >> 2) & 3
        if mode < 2:
            self.set_prg16(0, 8 | (b & 6))
            self.set_prg16(1, 9 | (b & 6))
        elif mode == 2:
            self.set_prg16(0, 8)
            self.set_prg16(1, 8 | b)
        else:
            self.set_prg16(0, 8 | b)
            self.set_prg16(1, 15)

    def cpu_clock(self, cycles):
        if not self.chr0 & 0x10:
            self.count += cycles
            if self.count >= self.DIP:
                self.count = 0
                self.irq_pending = True


class Cheapocabra(Mapper):
    """Mapper 111 (GTROM)."""

    def __init__(self, rom):
        super().__init__(rom)
        self.chr = bytearray(32768)
        self.chr_count1 = 32
        self.chr_writable = True
        self.four_screen = True
        self._mirroring = "four-screen"
        self.reg = 0
        self._update()

    def _update(self):
        self.set_prg32(self.reg & 0x0F)
        self.set_chr8((self.reg >> 4) & 1)
        self._update_nt()

    def _update_nt(self):
        base = 0x6000 if self.reg & 0x20 else 0x4000
        view = memoryview(self.chr)
        self.nt = [view[base + i * 1024:base + (i + 1) * 1024] for i in range(4)]

    def cpu_write(self, addr, val):
        if (0x5000 <= addr < 0x6000) or (0x7000 <= addr < 0x8000):
            self.reg = val
            self._update()


class Mapper112(Mapper):
    """NTDEC ASDER."""

    def __init__(self, rom):
        super().__init__(rom)
        self.cmd = 0
        self.r = [0] * 8
        self.hi = 0
        self._update()

    def _update(self):
        r = self.r
        self.set_prg8(0, r[0])
        self.set_prg8(1, r[1])
        self.set_prg16(1, -1)
        self.set_chr2(0, r[2] >> 1)
        self.set_chr2(1, r[3] >> 1)
        for i in range(4):
            self.set_chr1(4 + i, r[4 + i] | ((self.hi << (4 - i)) & 0x100))

    def write_reg(self, addr, val):
        r = addr & 0xE001
        if r == 0x8000:
            self.cmd = val & 7
        elif r == 0xA000:
            self.r[self.cmd] = val
            self._update()
        elif r == 0xC000:
            self.hi = val
            self._update()
        elif r == 0xE000:
            self.mirror_vh(val & 1)


class Mapper117(Mapper):
    """Future Media."""

    def __init__(self, rom):
        super().__init__(rom)
        self.irq_latch = 0
        self.count = 0
        self.enable = 0
        self.set_prg32(-1)

    def write_reg(self, addr, val):
        if addr < 0x8004:
            self.set_prg8(addr & 3, val)
        elif 0xA000 <= addr <= 0xA007:
            self.set_chr1(addr & 7, val)
        elif addr == 0xC001:
            self.irq_latch = val
        elif addr == 0xC002:
            self.irq_pending = False
        elif addr == 0xC003:
            self.count = self.irq_latch
            self.enable |= 2
        elif addr == 0xD000:
            self.mirror_vh(val & 1)
        elif addr == 0xE000:
            self.enable = (self.enable & 2) | (val & 1)
            self.irq_pending = False

    def scanline_tick(self):
        if self.enable == 3 and self.count:
            self.count -= 1
            if not self.count:
                self.enable &= 1
                self.irq_pending = True


class Mapper122(Mapper):
    """JY043."""

    def write_reg(self, addr, val):
        self.set_chr4(addr & 1, val)


class Mapper151(Mapper):
    """Vs. System VRC1 dumps with raw register order."""

    def __init__(self, rom):
        super().__init__(rom)
        for i in range(3):
            self.set_prg8(i, 0)
        self.set_prg8(3, -1)

    def write_reg(self, addr, val):
        r = (addr >> 12) & 7
        if r in (0, 2, 4):
            self.set_prg8(r >> 1, val)
        elif r >= 6:
            self.set_chr4(r - 6, val)


class Mapper156(Mapper):
    """Daou Infosys DIS23C01."""

    def __init__(self, rom):
        super().__init__(rom)
        self.c = [0] * 8
        self.set_prg16(1, -1)
        self.mirroring = "one-screen-lo"
        for i in range(8):
            self.set_chr1(i, 0)

    def write_reg(self, addr, val):
        if 0xC000 <= addr < 0xC010:
            r = addr & 0x0F
            i = (r & 3) | ((r & 8) >> 1)
            if r & 4:
                self.c[i] = (self.c[i] & 0x00FF) | (val << 8)
            else:
                self.c[i] = (self.c[i] & 0xFF00) | val
            self.set_chr1(i, self.c[i])
        elif addr == 0xC010:
            self.set_prg16(0, val)
        elif addr == 0xC014:
            self.mirror_vh(val & 1)


class Waixing163(Mapper):
    """Mappers 162 (FS304), 163 (Nanjing) and 164 (Dongda PEC-9588)."""

    def __init__(self, rom):
        super().__init__(rom)
        self.num = rom.header.mapper
        self.r = [0] * 8
        self._update()

    def _update(self):
        r = self.r
        n = self.num
        if n == 162:
            b = (r[2] << 4) | (r[0] & 0x0C)
            if r[3] & 4:
                b |= (r[0] & 2)
                b |= (r[0] & 1) if r[3] & 1 else ((r[1] >> 1) & 1)
            else:
                b |= 2 | (1 if r[3] & 1 else (r[1] >> 1) & 1)
            self.set_prg32(b)
        elif n == 163:
            self.set_prg32((r[2] << 4) | (r[0] & 0x0F)
                           | (0 if r[3] & 4 else 3))
        else:
            lo = (r[0] & 0x0F) | ((r[0] >> 1) & 0x10)
            hi = r[1] << 5
            m = ((r[0] >> 5) & 2) | ((r[0] >> 4) & 1)
            if m == 0:
                self.set_prg16(0, hi | lo)
                self.set_prg16(1, hi | 0x1F)
            elif m == 2:
                self.set_prg16(0, hi | lo)
                self.set_prg16(1, hi | (0x1C if lo >= 0x1C else 0x1E))
            elif m == 3:
                if lo & 0x10:
                    b = hi | ((lo << 1) & 0x10) | (lo & 0x0F)
                    self.set_prg16(0, b)
                    self.set_prg16(1, b | 0x0F)
                else:
                    self.set_prg32((hi >> 1) | lo)
            self.mirror_vh((r[0] & 0x10) and not (r[3] & 0x80))
        if n != 164 and not r[0] & 0x80:
            self.set_chr8(0)

    def read_low(self, addr):
        if 0x5000 <= addr < 0x5800:
            if self.num == 163:
                return ~self.r[1] & 0x04
            return 0
        return addr >> 8

    def write_low(self, addr, val):
        if not 0x5000 <= addr < 0x5800:
            return
        r = self.r
        if self.num == 164:
            r[(addr >> 8) & 7] = val
        elif self.num == 162:
            r[(addr >> 8) & 3] = val
        else:
            i = (addr >> 8) & 3
            if r[3] & 1 and i <= (1 if self.prg_count8 == 128 else 2):
                val = (val & ~3) | ((val >> 1) & 1) | ((val << 1) & 2)
            if addr & 1:
                if r[1] & 1 and not val & 1:
                    r[1] ^= 4
            else:
                r[i] = val
        self._update()

    def on_scanline(self, line, rendering):
        # 162/163 swap the 4K pattern half in the middle of the picture.
        if self.num != 164 and self.r[0] & 0x80:
            if line < 239:
                b = 1 if line >= 127 else 0
                self.set_chr4(0, b)
                self.set_chr4(1, b)
            else:
                self.set_chr8(0)

    def button_reset(self):
        self.r = [0] * 8
        self._update()


class Subor(Mapper):
    """Mappers 166 / 167."""

    def __init__(self, rom):
        super().__init__(rom)
        self.m167 = rom.header.mapper == 167
        self.r = [0] * 4
        self._update()

    def _update(self):
        r = self.r
        base = ((r[0] ^ r[1]) & 0x10) << 1
        b = base + ((r[2] ^ r[3]) & 0x1F)
        x = 1 if self.m167 else 0
        if r[1] & 8:
            b &= ~1
            self.set_prg16(0, b + x)
            self.set_prg16(1, b + (1 - x))
        elif r[1] & 4:
            self.set_prg16(0, 0x1F)
            self.set_prg16(1, b)
        else:
            self.set_prg16(0, b)
            self.set_prg16(1, 0x20 if x else 7)
        self.mirror_vh(r[0] & 1)

    def write_reg(self, addr, val):
        self.r[(addr >> 13) & 3] = val
        self._update()


class RacerMate(Mapper):
    """Mapper 168: RacerMate Challenge II."""
    needs_cpu_clock = True

    def __init__(self, rom):
        super().__init__(rom)
        self.chr = bytearray(65536)
        self.chr_count1 = 64
        self.chr_writable = True
        self.held = False
        self.count = 0
        self.set_prg16(1, -1)
        self.set_chr4(1, 0)

    def write_reg(self, addr, val):
        if addr < 0xC000:
            self.set_prg16(0, val >> 6)
            self.set_chr4(1, val & 0x0F)
        else:
            self.held = bool(val & 4)
            if self.held:
                self.count = 0
                self.irq_pending = False

    def cpu_clock(self, cycles):
        if not self.held:
            self.count = (self.count + cycles) & 0x7FF
            self.irq_pending = bool(self.count & 0x400)


class Mapper170(Mapper):
    """Fujiya NROM with a one-bit protection latch."""

    def __init__(self, rom):
        super().__init__(rom)
        self.reg = 0
        self.set_prg16(1, -1)

    def cpu_read(self, addr):
        if addr in (0x7001, 0x7777):
            return self.reg | ((addr >> 8) & 0x7F)
        return super().cpu_read(addr)

    def cpu_write(self, addr, val):
        if addr in (0x6502, 0x7000):
            self.reg = (val << 1) & 0x80


class Mapper175(Mapper):
    """Kaiser KS122: the bank only changes when the reset vector is read."""
    plain_prg = False

    def __init__(self, rom):
        super().__init__(rom)
        self.reg = 0
        self.delay = False
        self._update()

    def _update(self):
        self.set_chr8(self.reg)
        if not self.delay:
            self.set_prg16(0, self.reg)
            self.set_prg8(2, self.reg << 1)
        self.set_prg8(3, (self.reg << 1) + 1)

    def cpu_read(self, addr):
        if addr == 0xFFFC:
            self.delay = False
            self._update()
        return super().cpu_read(addr)

    def write_reg(self, addr, val):
        if addr == 0x8000:
            self.mirror_vh(val & 4)
            self.delay = True
        elif addr == 0xA000:
            self.reg = val & 0x0F
            self.delay = True
            self._update()


class Mapper178(Mapper):
    """Waixing FS305 / Nanjing NJ0430."""

    def __init__(self, rom):
        super().__init__(rom)
        if len(self.prg_ram) < 32768:
            self.prg_ram.extend(bytes(32768 - len(self.prg_ram)))
        self.r = [0] * 4
        self._update()

    def _update(self):
        r = self.r
        b = (r[2] << 3) | (r[1] & 7)
        if r[0] & 2:
            self.set_prg16(0, b)
            self.set_prg16(1, (r[2] << 3) | ((6 | (r[1] & 1)) if r[0] & 4 else 7))
        elif r[0] & 4:
            self.set_prg16x2(b)
        else:
            self.set_prg32(b >> 1)
        self.mirror_vh(r[0] & 1)

    def cpu_read(self, addr):
        if 0x6000 <= addr < 0x8000:
            return self.prg_ram[((self.r[3] & 3) << 13) | (addr & 0x1FFF)]
        return super().cpu_read(addr)

    def cpu_write(self, addr, val):
        if 0x6000 <= addr < 0x8000:
            self.prg_ram[((self.r[3] & 3) << 13) | (addr & 0x1FFF)] = val
        elif 0x4800 <= addr < 0x5000:
            self.r[addr & 3] = val
            self._update()

    def button_reset(self):
        self.r = [0] * 4
        self._update()


class StudyBox186(Mapper):
    """Mapper 186: Fukutake Study Box."""

    def __init__(self, rom):
        super().__init__(rom)
        if len(self.prg_ram) < 32768:
            self.prg_ram.extend(bytes(32768 - len(self.prg_ram)))
        self.work = bytearray(3072)
        self.bank = 0
        self.set_prg16x2(0)

    def cpu_read(self, addr):
        if 0x4400 <= addr < 0x5000:
            return self.work[addr - 0x4400]
        if 0x4200 <= addr < 0x4400:
            return {0x4200: 0, 0x4201: 0, 0x4202: 0x40, 0x4203: 0}.get(addr, 0xFF)
        if 0x6000 <= addr < 0x8000:
            return self.prg_ram[(self.bank << 13) | (addr & 0x1FFF)]
        return super().cpu_read(addr)

    def cpu_write(self, addr, val):
        if 0x4400 <= addr < 0x5000:
            self.work[addr - 0x4400] = val
        elif 0x4200 <= addr < 0x4400:
            if addr & 3 == 0:
                self.bank = val >> 6
            elif addr & 3 == 1:
                self.set_prg16(0, val)
        elif 0x6000 <= addr < 0x8000:
            self.prg_ram[(self.bank << 13) | (addr & 0x1FFF)] = val


class Karaoke(Mapper):
    """Mapper 188: Bandai Karaoke Studio (built-in ROM first)."""

    def __init__(self, rom):
        super().__init__(rom)
        self.set_prg16(0, 0)
        self.set_prg16(1, 7)

    def cpu_read(self, addr):
        if 0x6000 <= addr < 0x8000:
            return 0x03                 # both microphone buttons released
        return super().cpu_read(addr)

    def write_reg(self, addr, val):
        if val & 0x10:
            self.set_prg16(0, val & 7)
        else:
            self.set_prg16(0, 8 | (val & 7)
                           if self.prg_count8 > 16 else val & 7)
        self.mirror_vh(val & 0x20)


class Mapper190(Mapper):
    """Magic Kid Googoo."""

    def __init__(self, rom):
        super().__init__(rom)
        self.mirroring = "vertical"
        self.set_prg16x2(0)
        for i in range(4):
            self.set_chr2(i, 0)

    def write_reg(self, addr, val):
        r = addr & 0xE000
        if r == 0x8000:
            self.set_prg16(0, val & 7)
        elif r == 0xC000:
            self.set_prg16(0, 8 | (val & 7))
        elif r == 0xA000:
            self.set_chr2(addr & 3, val)


class Mapper193(Mapper):
    """NTDEC TC-112."""

    def __init__(self, rom):
        super().__init__(rom)
        self.set_prg32(-1)
        self.set_prg8(0, 0)
        self.set_chr4(1, 0)

    def cpu_write(self, addr, val):
        if 0x6000 <= addr < 0x8000:
            r = addr & 3
            if r == 0:
                self.set_chr4(0, val >> 2)
            elif r < 3:
                self.set_chr2(1 + r, val >> 1)
            else:
                self.set_prg8(0, val)


class MagicFloor(Mapper):
    """Mapper 218: the console's own nametable RAM doubles as CHR-RAM."""

    def __init__(self, rom):
        super().__init__(rom)
        h = rom.header
        if h.four_screen:
            self.four_screen = False
            v = h.mirroring == "vertical"
            self.mirroring = "one-screen-hi" if v else "one-screen-lo"
            line = 3 if v else 2
        else:
            line = 0 if h.mirroring == "vertical" else 1
        self.pages = tuple((i >> line) & 1 for i in range(8))

    def ppu_read(self, addr):
        return self._ci[self.pages[addr >> 10]][addr & 0x3FF]

    def ppu_write(self, addr, val):
        self._ci[self.pages[addr >> 10]][addr & 0x3FF] = val


class Mapper230(Mapper):
    """22-in-1 (reset toggles between Contra and the menu)."""

    def __init__(self, rom):
        super().__init__(rom)
        self.reg = 0
        self.contra = False
        self._update()

    def _update(self):
        v = self.reg
        if self.contra:
            self.set_prg16(0, v & 7)
            self.set_prg16(1, 7)
            self.mirroring = "vertical"
        else:
            b = (v & 0x1F) + 8
            if v & 0x20:
                self.set_prg16x2(b)
            else:
                self.set_prg32(b >> 1)
            self.mirror_vh(not (v & 0x40))

    def write_reg(self, addr, val):
        self.reg = val
        self._update()

    def button_reset(self):
        self.contra = not self.contra
        self.reg = 0
        self._update()


class Mapper233(Mapper):
    """42-in-1 (reset swaps the 512K halves)."""

    def __init__(self, rom):
        super().__init__(rom)
        self.half = 0
        self.write_reg(0x8000, 0)

    def write_reg(self, addr, val):
        b = (val & 0x1F) | (self.half << 5)
        if val & 0x20:
            self.set_prg16x2(b)
        else:
            self.set_prg32(b >> 1)
        m = val >> 6
        if m == 0:
            self.set_nt(0, 0, 0, 1)
        elif m == 3:
            self.mirroring = "one-screen-hi"
        else:
            self.mirror_vh(m == 2)

    def button_reset(self):
        self.half ^= 1
        self.write_reg(0x8000, 0)


class Maxi15(Mapper):
    """Mapper 234: Maxi 15, banked by reads near the end of the ROM."""
    plain_prg = False

    def __init__(self, rom):
        super().__init__(rom)
        self.r = [0, 0, 0]
        self._update()

    def _update(self):
        r0, _, r2 = self.r
        if r0 & 0x40:
            self.set_prg32((r0 & 0x0E) | (r2 & 1))
            self.set_chr8(((r0 << 2) & 0x38) | ((r2 >> 4) & 7))
        else:
            self.set_prg32(r0 & 0x0F)
            self.set_chr8(((r0 << 2) & 0x3C) | ((r2 >> 4) & 3))
        self.mirror_vh(r0 & 0x80)

    def _snoop(self, addr, v):
        if 0xFF80 <= addr < 0xFFA0:
            if not self.r[0] & 0x3F:
                self.r[0] = v
                self._update()
        elif 0xFFC0 <= addr < 0xFFE0:
            if not self.r[0] & 0x3F:
                self.r[1] = v
        elif 0xFFE8 <= addr < 0xFFF8:
            self.r[2] = v
            self._update()

    def cpu_read(self, addr):
        v = super().cpu_read(addr)
        if addr >= 0xFF80:
            self._snoop(addr, v)
        return v

    def write_reg(self, addr, val):
        if addr >= 0xFF80:
            self._snoop(addr, val & super().cpu_read(addr))

    def button_reset(self):
        self.r = [0, 0, 0]
        self._update()


class Mapper236(_AddrLatch):
    """Realtec 8031 / 8155 / 8099 / 8106."""
    plain_prg = False

    def __init__(self, rom):
        self.r = [0, 0]
        super().__init__(rom)

    def latch(self, a, v):
        self.r[(a >> 14) & 1] = a & 0xFF
        r0, r1 = self.r
        if self.rom.has_chr_ram:
            b = (r1 & 7) | ((r0 & 0x1F) << 3)
        else:
            b = r1 & 0x0F
            self.set_chr8(r0 & 0x0F)
        m = (r1 >> 4) & 3
        if m < 2:
            self.set_prg16(0, b)
            self.set_prg16(1, b | 7)
        elif m == 2:
            self.set_prg32(b >> 1)
        else:
            self.set_prg16x2(b)
        self.mirror_vh(r0 & 0x20)

    def cpu_read(self, addr):
        if addr >= 0x8000 and ((self.r[1] >> 4) & 3) == 1:
            addr = (addr & ~0x0F) | self.dip
        return super().cpu_read(addr)

    def button_reset(self):
        self.r = [0, 0]
        super().button_reset()


class Mapper237(Mapper):
    """Teletubbies / Y2K 420-in-1."""
    plain_prg = False

    def __init__(self, rom):
        super().__init__(rom)
        self.r = [0, 0]
        self.dip = 0
        self._update()

    def _update(self):
        r0, r1 = self.r
        b = r1 & 7
        base = (r1 & 0x18) | ((r0 & 4) << 3)
        m = r1 >> 6
        self.set_prg16(0, base | (b & ~(m & 1)))
        self.set_prg16(1, base | ((b | (m & 1)) if m & 2 else 7))
        self.mirror_vh(r1 & 0x20)

    def cpu_read(self, addr):
        if addr >= 0x8000 and (self.r[0] & 3) == 1:
            return self.dip & 3
        return super().cpu_read(addr)

    def write_reg(self, addr, val):
        if not self.r[0] & 2:
            self.r[0] = addr & 0x0F
            self.r[1] = val
        else:
            self.r[1] = (self.r[1] & 0xF8) | (val & 7)
        self._update()

    def button_reset(self):
        self.r = [0, 0]
        self.dip += 1
        self._update()


class Mapper246(Mapper):
    """Fong Shen Bang."""

    def __init__(self, rom):
        super().__init__(rom)
        self.set_prg32(-1)
        for i in range(4):
            self.set_prg8(i, 0xFF)
            self.set_chr2(i, 0)

    def cpu_write(self, addr, val):
        if 0x6000 <= addr < 0x6800:
            r = addr & 7
            if r < 4:
                self.set_prg8(r, val)
            else:
                self.set_chr2(r - 4, val)
        else:
            super().cpu_write(addr, val)


# --- MMC3 clones with outer banks or mixed CHR-RAM ------------------------------

class _MMC3Outer(MMC3):
    """MMC3 with extra registers in `ex`; subclasses place the banks."""
    ex_init = (0, 0, 0, 0)

    def __init__(self, rom):
        self.ex = list(self.ex_init)
        self.sub = rom.header.submapper
        self.dip = 0
        super().__init__(rom)

    def button_reset(self):
        self.ex = list(self.ex_init)
        self.dip += 1
        self.bank_select = 0
        self.regs = [0, 2, 4, 5, 6, 7, 0, 1]
        self.irq_enable = False
        self.irq_pending = False
        self._update()

    def _mode_prg(self, mode, bank):
        """mode: 0 = MMC3, 1 = 16K mirrored, 2 = 32K."""
        if mode == 1:
            self.set_prg16x2(bank)
        elif mode == 2:
            self.set_prg32(bank >> 1)
        else:
            super()._update_prg()


class Mapper12(_MMC3Outer):
    """Gouder SL-5020B (Dragon Ball Z 5)."""

    def _update_chr(self):
        inv = 4 if (self.bank_select & 0x80) else 0
        for i, b in enumerate(self._chr_banks()):
            slot = i ^ inv
            self.set_chr1(slot, b | (self.ex[slot >> 2] << 8))

    def read_low(self, addr):
        return 1 if addr >= 0x4100 else addr >> 8

    def write_low(self, addr, val):
        if addr >= 0x4100:
            self.ex[0] = val & 1
            self.ex[1] = (val >> 4) & 1
            self._update()


class MMC3Multi37(_MMC3Outer):
    """Super Mario Bros. + Tetris + Nintendo World Cup."""

    def _prg_bank(self, b):
        x = self.ex[0]
        return (b & (0x0F if x == 2 else 7)) | (x << 3)

    def _chr_bank(self, b):
        return (b & 0x7F) | (self.ex[0] << 6)

    def cpu_write(self, addr, val):
        if 0x6000 <= addr < 0x8000:
            self.ex[0] = (val & 6) >> 1
            self._update()
        else:
            super().cpu_write(addr, val)


class Mapper44(_MMC3Outer):
    def _prg_bank(self, b):
        x = self.ex[0]
        return (b & (0x1F if x >= 6 else 0x0F)) | (x << 4)

    def _chr_bank(self, b):
        x = self.ex[0]
        return (b & (0xFF if x >= 6 else 0x7F)) | (x << 7)

    def write_reg(self, addr, val):
        if (addr & 0xE001) == 0xA001:
            self.ex[0] = min(val & 7, 6)
            self._update()
        else:
            super().write_reg(addr, val)


class Mapper45(_MMC3Outer):
    ex_init = (0, 0, 0x0F, 0, 0)

    def _prg_bank(self, b):
        x = self.ex
        m = ~x[3] & 0x3F
        o = x[1] | ((x[2] << 2) & 0x300)
        return (b & m) | (o & ~m)

    def _chr_bank(self, b):
        if self.rom.has_chr_ram:
            return b
        x = self.ex
        m = 0xFF >> (~x[2] & 0x0F)
        o = x[0] | ((x[2] << 4) & 0xF00)
        return (b & m) | (o & ~m)

    def read_low(self, addr):
        # Menu selector: solder pads pull one address line at a time.
        if addr >= 0x5000:
            bit = 1 << ((self.dip & 7) + 4)
            return (addr >> 8) | (1 if addr & (bit | (bit - 1)) else 0)
        return addr >> 8

    def cpu_write(self, addr, val):
        if 0x6000 <= addr < 0x8000 and not self.ex[3] & 0x40:
            x = self.ex
            x[x[4]] = val
            x[4] = (x[4] + 1) & 3
            self._update()
        else:
            super().cpu_write(addr, val)


class Mapper49(_MMC3Outer):
    def _update_prg(self):
        x = self.ex[0]
        if x & 1:
            super()._update_prg()
        else:
            self.set_prg32((x >> 4) & 0x0F)

    def _prg_bank(self, b):
        return (b & 0x0F) | ((self.ex[0] & 0xC0) >> 2)

    def _chr_bank(self, b):
        return (b & 0x7F) | ((self.ex[0] & 0xC0) << 1)

    def cpu_write(self, addr, val):
        if 0x6000 <= addr < 0x8000:
            self.ex[0] = val
            self._update()
        else:
            super().cpu_write(addr, val)


class Mapper52(_MMC3Outer):
    def _prg_bank(self, b):
        x = self.ex[0]
        o = ((x & 6) | ((x >> 3) & x & 1)) << 4
        return o | (b & (0x0F if x & 8 else 0x1F))

    def _chr_bank(self, b):
        x = self.ex[0]
        o = (((x >> 4) & 2) | (x & 4) | ((x >> 6) & (x >> 4) & 1)) << 7
        return o | (b & (0x7F if x & 0x40 else 0xFF))

    def cpu_write(self, addr, val):
        if 0x6000 <= addr < 0x8000 and not self.ex[1]:
            self.ex[0] = val
            self.ex[1] = val & 0x80
            self._update()
        else:
            super().cpu_write(addr, val)


class _MMC3ChrRam(MMC3):
    """Waixing-style MMC3 with a few CHR pages replaced by RAM."""
    ram_pages = {74: (8, 9), 192: (8, 9, 10, 11), 194: (0, 1)}
    ram_mask, ram_match = 0, 1          # never matches unless overridden

    def __init__(self, rom):
        self.pages = self.ram_pages.get(rom.header.mapper, ())
        self.low = bytearray(4096)
        super().__init__(rom)
        self.add_chr_ram(4096)
        self._update()

    def _update_chr(self):
        inv = 4 if (self.bank_select & 0x80) else 0
        for i, b in enumerate(self._chr_banks()):
            if b in self.pages or (b & self.ram_mask) == self.ram_match:
                self.set_chr_ram1(i ^ inv, b)
            else:
                self.set_chr1(i ^ inv, b)

    def read_low(self, addr):
        return self.low[addr & 0xFFF] if addr >= 0x5000 else addr >> 8

    def write_low(self, addr, val):
        if addr >= 0x5000:
            self.low[addr & 0xFFF] = val


class Mapper195(_MMC3ChrRam):
    """Waixing FS303: writing to CHR-ROM re-aims the RAM window."""
    _MATCH = (0x28, 0x00, 0x4C, 0x64, 0x46, 0x7C, 0x0A, 0xFF)

    def __init__(self, rom):
        self.ram_mask = 0xFC
        self.ram_match = 0x00
        super().__init__(rom)

    def ppu_write(self, addr, val):
        a = addr ^ (0x1000 if self.bank_select & 0x80 else 0)
        b = self.regs[a >> 11 if a < 0x1000 else (a >> 10) - 2]
        if b & 0x80:
            if b & 0x10:
                self.ram_mask, self.ram_match = 0x00, 0xFF
            else:
                i = ((1 if b & 2 else 0) | (2 if b & 8 else 0)
                     | (4 if b & 0x40 else 0))
                self.ram_mask = 0xFE if b & 0x40 else 0xFC
                self.ram_match = self._MATCH[i]
            self._update_chr()
        super().ppu_write(addr, val)


class Waixing198(MMC3):
    """Mappers 198 / 199: 1 MB PRG with extra RAM at $5000."""

    def __init__(self, rom):
        self.low = bytearray(4096)
        super().__init__(rom)

    def _prg_bank(self, b):
        b &= 0xFF
        if self.header.mapper == 198 and self.prg_count8 > 64:
            b &= 0x4F if b & 0x40 else 0x3F
        return b

    def _update_chr(self):
        if self.rom.has_chr_ram:
            self.set_chr8(0)
        else:
            super()._update_chr()

    def read_low(self, addr):
        return self.low[addr & 0xFFF] if addr >= 0x5000 else addr >> 8

    def write_low(self, addr, val):
        if addr >= 0x5000:
            self.low[addr & 0xFFF] = val


class Mapper114(_MMC3Outer):
    """Sugar Softec scrambled MMC3 (Lion King, Boogerman)."""
    _PERM = ((0, 3, 1, 5, 6, 7, 2, 4), (0, 2, 5, 3, 6, 1, 7, 4))
    _ADDR = ({0x8001: 0xA000, 0xA000: 0x8000, 0xC000: 0x8001, 0xA001: 0xC000,
              0xC001: 0xC001, 0xE000: 0xE000, 0xE001: 0xE001},
             {0x8001: 0x8001, 0xA000: 0x8000, 0xA001: 0xC001, 0xC000: 0xA000,
              0xC001: 0xC000, 0xE000: 0xE000, 0xE001: 0xE001})

    def _update_prg(self):
        x = self.ex[0]
        self._mode_prg((2 if x & 0x20 else 1) if x & 0x80 else 0, x & 0x0F)

    def _chr_bank(self, b):
        return b | ((self.ex[1] & 1) << 8)

    def cpu_write(self, addr, val):
        if addr < 0x8000:
            if addr >= 0x6000:
                self.ex[addr & 1] = val
                self._update()
            return
        k = 1 if self.sub == 1 else 0
        a = addr & 0xE001
        if a == 0xA000:
            val = (val & 0xC0) | self._PERM[k][val & 7]
        a = self._ADDR[k].get(a)
        if a is not None:
            super().cpu_write(a, val)


class Mapper115(_MMC3Outer):
    """Kasheng SFC-02B / SFC-03."""

    def _update_prg(self):
        x = self.ex[0]
        o = (x & 0x0F) | ((x >> 2) & 0x10)
        self._mode_prg((2 if x & 0x20 else 1) if x & 0x80 else 0, o)

    def _prg_bank(self, b):
        return (b & 0x1F) | ((self.ex[0] & 0x40) >> 1)

    def _chr_bank(self, b):
        return b | ((self.ex[1] & 1) << 8)

    def cpu_read(self, addr):
        if 0x6000 <= addr < 0x8000:
            return self.ex[2] if (addr & 3) == 2 else addr >> 8
        return super().cpu_read(addr)

    def cpu_write(self, addr, val):
        if 0x6000 <= addr < 0x8000:
            self.ex[addr & 3] = val
            self._update()
        else:
            super().cpu_write(addr, val)


class Mapper121(_MMC3Outer):
    """Kasheng A971x (The Panda Prince, Sonic 3D Blast 6)."""
    ex_init = (0, 0, 0, 0x80, 0, 0, 0, 0)
    _PROT = (0x83, 0x83, 0x42, 0x00)

    def _update_prg(self):
        x = self.ex
        super()._update_prg()
        if x[5] & 0x3F:
            hi = (x[3] & 0x80) >> 2
            self.set_prg8(3, x[0] | hi)
            self.set_prg8(2, x[1] | hi)
            self.set_prg8(1, x[2] | hi)

    def _prg_bank(self, b):
        return (b & 0x1F) | ((self.ex[3] & 0x80) >> 2)

    def _update_chr(self):
        inv = 4 if (self.bank_select & 0x80) else 0
        same = len(self.prg) == len(self.rom.chr)
        for i, b in enumerate(self._chr_banks()):
            slot = i ^ inv
            hi = ((self.ex[3] & 0x80) << 1) if same else (slot & 4) << 6
            self.set_chr1(slot, b | hi)

    def _protect(self):
        x = self.ex
        m = x[5] & 0x3F
        if m in (0x20, 0x29, 0x2B, 0x3C, 0x3F):
            x[7], x[0] = 1, x[6]
        elif m == 0x26:
            x[7], x[0] = 0, x[6]
        elif m == 0x2C:
            x[7] = 1
            if x[6]:
                x[0] = x[6]
        elif m == 0x28:
            x[7], x[1] = 0, x[6]
        elif m == 0x2A:
            x[7], x[2] = 0, x[6]
        elif m != 0x2F:
            x[5] = 0

    def read_low(self, addr):
        return self.ex[4] if addr >= 0x5000 else addr >> 8

    def write_low(self, addr, val):
        if addr >= 0x5000:
            self.ex[4] = self._PROT[val & 3]
            if (addr & 0x5180) == 0x5180:
                self.ex[3] = val
                self._update()

    def write_reg(self, addr, val):
        a = addr & 0xE003
        if a == 0x8003:
            self.ex[5] = val
            self._protect()
            addr = 0x8000
        elif a == 0x8001:
            self.ex[6] = int(f"{val & 0x3F:06b}"[::-1], 2)
            if not self.ex[7]:
                self._protect()
        super().write_reg(addr, val)


class Mapper123(_MMC3Outer):
    """Kasheng H2288."""

    def _update_prg(self):
        x = self.ex[0]
        b = (x & 5) | ((x & 8) >> 2) | ((x & 0x20) >> 2)
        self._mode_prg((2 if x & 2 else 1) if x & 0x40 else 0, b)

    def write_low(self, addr, val):
        if 0x5800 <= addr < 0x6000:
            self.ex[addr & 1] = val
            self._update()

    def write_reg(self, addr, val):
        if (addr & 0xE001) == 0x8000:
            val = (val & 0xC0) | Mapper114._PERM[0][val & 7]
        super().write_reg(addr, val)


class Mapper126(_MMC3Outer):
    """PowerJoy 84-in-1 (PJ-008) and relatives."""

    def _update_prg(self):
        x0, x1, _, x3 = self.ex[:4]
        m = 0x0F if x0 & 0x40 else 0x1F
        o = ((x0 << 4) & 0x70) | (((x0 ^ 0x20) << 3) & 0x180)
        if self.sub == 1:
            o = (o & 0x7F) | ((o >> 1) & 0x80)
        elif self.sub == 2:
            o = (o & 0x7F) | ((x1 << 5) & 0x80)
        r = self.regs
        banks = [r[6], r[7], 0xFE, 0xFF]
        if self.bank_select & 0x40:
            banks[0], banks[2] = banks[2], banks[0]
        pick = 2 if (x3 & 0x0D) == 0x0D else 0 if x3 & 1 else 3
        for i in range(4):
            v = banks[i & pick]
            if x3 & 8:
                k = x3 & 3
                if k == 0:
                    v = (v & 3) | ((v << 1) & ~3)
                elif k == 1:
                    v = (i & 3) | ((v << 1) & ~1)
                elif k == 2:
                    v = (v & 3) | ((v << 2) & ~3)
                else:
                    v = i | ((v << 2) & ~3)
            elif x3 & 1:
                v = (i & 1) | (v & ~1)
                if x3 & 2:
                    v = (i & 2) | (v & ~2)
            self.set_prg8(i, (v & m) | (o & ~m))

    def _update_chr(self):
        x0, _, x2, x3 = self.ex[:4]
        m = 0x7F if x0 & 0x80 else 0xFF
        o = (((x0 << 4) & 0x080) | (((x0 ^ 0x20) << 3) & 0x100)
             | ((x0 << 5) & 0x200))
        if x3 & 0x10:
            self.set_chr8((x2 & (m >> 3)) | ((o & ~m) >> 3))
            return
        inv = 4 if (self.bank_select & 0x80) else 0
        for i, b in enumerate(self._chr_banks()):
            self.set_chr1(i ^ inv, (b & m) | (o & ~m))

    def cpu_write(self, addr, val):
        if not 0x6000 <= addr < 0x8000:
            super().cpu_write(addr, val)
            return
        x = self.ex
        r = addr & 3
        if r == 2:
            m = 0xFF & ~(0xF0 if x[2] & 0x80 else 0) & ~((x[2] >> 3) & 0x0E)
            x[2] = (x[2] & ~m) | (val & m)
        elif not x[3] & 0x80:
            x[r] = val
        self.prg_ram[addr & 0x1FFF] = val
        self._update()

    def write_reg(self, addr, val):
        if (self.ex[3] & 9) == 9:
            addr = 0x8001
        super().write_reg(addr, val)


class Mapper134(_MMC3Outer):
    """T4A54A / WX-KB4K."""

    def _update_prg(self):
        x0, x1 = self.ex[:2]
        m = 0x0F if x1 & 4 else 0x1F
        o = ((x1 << 4) & 0x30) | ((x0 << 2) & 0x40)
        if x1 & 0x80:
            b = self.regs[6]
            for i in range(4):
                v = (b & ~1) | (i & 1) if x1 & 8 else (b & ~3) | i
                self.set_prg8(i, (v & m) | (o & ~m))
        else:
            super()._update_prg()

    def _prg_bank(self, b):
        x0, x1 = self.ex[:2]
        m = 0x0F if x1 & 4 else 0x1F
        return (b & m) | ((((x1 << 4) & 0x30) | ((x0 << 2) & 0x40)) & ~m)

    def _update_chr(self):
        x0, x1, x2 = self.ex[:3]
        m = 0x7F if x1 & 0x40 else 0xFF
        o = ((x1 << 3) & 0x180) | ((x0 << 4) & 0x200)
        inv = 4 if (self.bank_select & 0x80) else 0
        for i, b in enumerate(self._chr_banks()):
            slot = i ^ inv
            if x0 & 8:
                b = (x2 << 3) | slot
            self.set_chr1(slot, (b & m) | (o & ~m))

    def cpu_write(self, addr, val):
        if 0x6000 <= addr < 0x8000:
            x = self.ex
            r = addr & 3
            if not x[0] & 0x80:
                x[r] = val
            elif r == 2:
                x[2] = (x[2] & ~3) | (val & 3)
            self._update()
        super().cpu_write(addr, val)


class Mapper165(MMC3):
    """Fire Emblem hack board: MMC3 PRG with MMC4-style CHR latches."""

    def __init__(self, rom):
        self.latches = [0, 0]
        super().__init__(rom)
        self.add_chr_ram(4096)
        self._update()

    def _update_chr(self):
        r = self.regs
        for half, b in ((0, r[1] if self.latches[0] else r[0]),
                        (4, r[4] if self.latches[1] else r[2])):
            for i in range(4):
                if b == 0:
                    self.set_chr_ram1(half + i, i)
                else:
                    self.set_chr1(half + i, (b & 0xFC) | i)

    def ppu_read(self, addr):
        v = self.chr[self.chr_map[addr >> 10] | (addr & 0x3FF)]
        tile = addr & 0x0FF8
        if tile in (0x0FD8, 0x0FE8):
            new = 1 if tile == 0x0FE8 else 0
            half = addr >> 12
            if new != self.latches[half]:
                self.latches[half] = new
                self._update_chr()
        return v


class Mapper176(_MMC3Outer):
    """BMC-FK23C(A) and Waixing FS005."""

    def __init__(self, rom):
        h = rom.header
        if h.is_nes2:
            self.kind = h.submapper
        elif h.battery:
            self.kind = 2
        else:
            p, c = len(rom.prg) >> 14, 0 if rom.has_chr_ram else len(rom.chr) >> 13
            self.kind = 0 if (p, c) in ((128, 256), (128, 128), (128, 64),
                                        (128, 0), (64, 64)) else 1
        self.fk = [0] * 8
        if self.kind == 1:
            self.fk[1] = 0xFF
        self.latch = 0
        self.wram_ctrl = 0x80
        super().__init__(rom)
        self.regs = [0, 2, 4, 5, 6, 7, 0, 1, 0xFE, 0xFF, 0xFF, 0xFF]
        if self.kind == 2 and len(self.prg_ram) < 32768:
            self.prg_ram.extend(bytes(32768 - len(self.prg_ram)))
        self.ensure_chr_ram(max(8192, self.header.chr_ram))
        self._update()

    def _update_prg(self):
        fk, r = self.fk, self.regs
        mode = fk[0] & 7
        m = 0x3F >> mode
        ext = fk[3] & 2 and len(r) > 8
        base = fk[1] & 0x7F
        k = self.kind
        if k == 1:
            if mode == 0 and ext:
                m = 0xFF
        elif k == 2:
            base |= (((fk[0] << 4) & 0x080) | ((fk[0] << 1) & 0x100)
                     | ((fk[2] << 3) & 0x600) | ((fk[2] << 6) & 0x800))
        elif k == 3:
            if mode == 0:
                m = 0xFF
            base |= fk[5] << 7
        elif k == 4:
            base |= fk[2] & 0x80
        elif k == 5:
            base = (base & 0x1F) | (fk[5] << 5)
        if mode < 3:
            o = (base << 1) & ~m
            b = [r[6], r[7], r[8] if ext else 0xFE, r[9] if ext else 0xFF]
            if self.bank_select & 0x40:
                b[0], b[2] = b[2], b[0]
            for i in range(4):
                self.set_prg8(i, (b[i] & m) | o)
        elif mode == 3:
            self.set_prg16x2(base)
        elif mode == 4:
            self.set_prg32(base >> 1)
        elif mode == 5:
            self.set_prg16(0, (self.latch & 7) | (base & ~7))
            self.set_prg16(1, base | 7)

    def _update_chr(self):
        fk, r = self.fk, self.regs
        o = fk[2] | ((fk[6] << 8) if self.kind == 3 else 0)
        if fk[0] & 0x40:
            m = 0
            if not fk[0] & 0x20 and self.kind in (1, 5):
                m = 1 if fk[0] & 0x10 else 3
            self.set_chr8((o if self.kind == 5 else o & ~m) | (self.latch & m))
            return
        inv = 4 if (self.bank_select & 0x80) else 0
        m = 0x7F if fk[0] & 0x10 else 0xFF
        o = (o << 3) & ~m
        if fk[3] & 2 and len(r) > 8:
            banks = (r[0], r[10], r[1], r[11], r[2], r[3], r[4], r[5])
        else:
            banks = self._chr_banks()
        for i, b in enumerate(banks):
            self.set_chr1(i ^ inv, (b & m) | o)

    def write_low(self, addr, val):
        if addr >= 0x5000:
            if self.kind == 2 and self.wram_ctrl & 0x20 \
                    and not self.wram_ctrl & 0x40:
                return
            if addr & (0x10 << (self.dip & 7)):
                self.fk[addr & (7 if self.kind == 3 else 3)] = val
                self._update()
        elif addr >= 0x4800 and self.kind == 5:
            self.fk[5] = val
            self._update()

    def write_reg(self, addr, val):
        self.latch = val
        a = addr & 0xE001
        if a == 0x8000:
            if not addr & 2:
                if self.kind == 2 and val in (0x46, 0x47):
                    val ^= 1
                self.bank_select = val
        elif a == 0x8001:
            if not addr & 2:
                i = self.bank_select & (0x0F if self.fk[3] & 2 else 7)
                if i < 12:
                    self.regs[i] = val
        elif a == 0xA000:
            if self.kind == 2:
                self.mirror4(val)
            else:
                self.mirror_vh(val & 1)
        elif a == 0xA001:
            self.wram_ctrl = val if val & 0x20 else val & 0xC0
        else:
            super().write_reg(addr, val)
        self._update()

    def _ram_off(self, addr):
        if self.kind == 2 and self.wram_ctrl & 0x20:
            return ((self.wram_ctrl & 3) << 13) | (addr & 0x1FFF)
        return addr & 0x1FFF

    def cpu_read(self, addr):
        if 0x6000 <= addr < 0x8000:
            return self.prg_ram[self._ram_off(addr)]
        return super().cpu_read(addr)

    def cpu_write(self, addr, val):
        if 0x6000 <= addr < 0x8000:
            self.prg_ram[self._ram_off(addr)] = val
        else:
            super().cpu_write(addr, val)


class Mapper182(_MMC3Outer):
    """YH-001 (Super Donkey Kong, Pocahontas)."""
    _ADDR = (0xA001, 0xA000, 0x8000, 0xC000, 0x8001, 0xC001, 0xE000, 0xE001)

    def _update_prg(self):
        x = self.ex[0]
        self._mode_prg((2 if x & 0x20 else 1) if x & 0x80 else 0, x)

    def _prg_bank(self, b):
        x = self.ex[1]
        m = 0x1F if x & 0x20 else 0x0F
        o = (0x10 if x & 2 else 0) | (0x20 if x & 0x10 else 0)
        return (b & m) | (o & ~m)

    def _chr_bank(self, b):
        x = self.ex[1]
        m = 0xFF if x & 0x40 else 0x7F
        o = (0x80 if x & 2 else 0) | (0x100 if x & 0x10 else 0)
        return (b & m) | (o & ~m)

    def cpu_write(self, addr, val):
        if 0x6000 <= addr < 0x8000:
            if not self.ex[1] & 1:
                self.ex[addr & 3] = val
                self._update()
        else:
            super().cpu_write(addr, val)

    def write_reg(self, addr, val):
        if (addr & 0xE001) == 0xA000:
            val = (val & 0xC0) | Mapper114._PERM[0][val & 7]
        super().write_reg(self._ADDR[((addr >> 12) & 6) | (addr & 1)], val)


class Mapper187(_MMC3Outer):
    """Kasheng A98402 (The King of Fighters 96)."""

    def _update_prg(self):
        x = self.ex[0]
        b = x & 0x1F
        if x & 0x80:
            if x & 0x20:
                self.set_prg32(b >> (2 if x & 0x40 else 1))
            else:
                self.set_prg16x2(b >> 1 if x & 0x40 else b)
        else:
            super()._update_prg()

    def _prg_bank(self, b):
        return b & 0x3F

    def _update_chr(self):
        inv = 4 if (self.bank_select & 0x80) else 0
        for i, b in enumerate(self._chr_banks()):
            slot = i ^ inv
            self.set_chr1(slot, b | ((slot & 4) << 6))

    def read_low(self, addr):
        if addr >= 0x5000:
            return Mapper121._PROT[self.ex[1] & 3]
        return addr >> 8

    def cpu_write(self, addr, val):
        if addr in (0x5000, 0x6000):
            self.ex[0] = val
            self._update()
        elif addr == 0x8000:
            self.ex[1] = 1
            super().cpu_write(addr, val)
        elif addr != 0x8001 or self.ex[1]:
            super().cpu_write(addr, val)


class Mapper189(_MMC3Outer):
    """TXC 01-22017-000 (Thunder Warrior)."""

    def _update_prg(self):
        self.set_prg32(self.ex[0] & 7)

    def cpu_write(self, addr, val):
        if 0x4120 <= addr < 0x8000:
            self.ex[0] = val | (val >> 4)
            self._update()
        else:
            super().cpu_write(addr, val)


class Mapper191(_MMC3Outer):
    """Sugar Softec / Waixing CHR-ROM + 2K CHR-RAM."""

    def __init__(self, rom):
        super().__init__(rom)
        self.has_reg = (self.sub == 1 if rom.header.is_nes2
                        else len(rom.chr) > 0x20000)
        self.ex[0] = 0 if self.has_reg else 3
        self.add_chr_ram(2048)
        self._update()

    def _update_chr(self):
        inv = 4 if (self.bank_select & 0x80) else 0
        ram = self.ex[0] & 3 == 3 and getattr(self, "chr_ram1", 0)
        for i, b in enumerate(self._chr_banks()):
            if ram and b & 0x80:
                self.set_chr_ram1(i ^ inv, b)
            else:
                self.set_chr1(i ^ inv, (b & 0x7F) | (0 if ram else 0x80))

    def write_reg(self, addr, val):
        if self.has_reg and 0x9000 <= addr < 0xA000 and addr & 0xFF == 0xAA:
            self.ex[0] = val
            self._update()
        else:
            super().write_reg(addr, val)


class Mapper196(_MMC3Outer):
    def _update_prg(self):
        if self.sub == 3:
            self.set_prg32(self.ex[0] >> 4)
        else:
            super()._update_prg()

    def read_low(self, addr):
        return self.dip & 0xFF if addr >= 0x5000 else addr >> 8

    def cpu_write(self, addr, val):
        if 0x6000 <= addr < 0x8000:
            self.ex[0] = val
            self._update()
            return
        if addr >= 0x8000:
            if self.sub in (1, 3):
                odd = (addr >> 1) & 1
            elif self.sub == 2:
                odd = (addr >> 2) & 1
            else:
                odd = (1 if addr & 0x0E else 0) ^ (addr & 1)
            addr = (addr & 0xF000) | odd
        super().cpu_write(addr, val)


class Mapper197(_MMC3Outer):
    """Super Fighter III: 2K CHR banks."""
    _SLOTS = ((0, 1, 4, 5), (2, 3, 6, 7), (0, 3, 4, 7), (0, 1, 4, 5))

    def _update_chr(self):
        inv = 4 if (self.bank_select & 0x80) else 0
        banks = self._chr_banks()
        hi = (self.ex[0] << 7) & 0x100
        for i, slot in enumerate(self._SLOTS[self.sub & 3]):
            self.set_chr2(i, banks[slot ^ inv] | hi)

    def _prg_bank(self, b):
        if self.ex[0] & 8:
            return (b & 0x0F) | ((self.ex[0] << 4) & 0x10)
        return b

    def cpu_write(self, addr, val):
        if self.sub == 3 and 0x6000 <= addr < 0x8000:
            self.ex[0] = val
            self._update()
        else:
            super().cpu_write(addr, val)


class Mapper205(_MMC3Outer):
    """JC-016-2 multicarts."""

    def _prg_bank(self, b):
        x = self.ex[0]
        m = 0x0F if x & 2 else 0x1F
        return (b & m) | ((x << 4) & ~m)

    def _chr_bank(self, b):
        x = self.ex[0]
        m = 0x7F if x & 2 else 0xFF
        return (b & m) | ((x << 7) & ~m)

    def cpu_write(self, addr, val):
        if 0x6000 <= addr < 0x8000:
            x = val & 3
            if x & 1 and self.dip & 1:
                x |= 2
            self.ex[0] = x
            self._update()
        else:
            super().cpu_write(addr, val)


class Mapper208(_MMC3Outer):
    """Gouder 37017 (Street Fighter IV)."""
    ex_init = (0, 0, 0, 0, 0, 0x11)

    @staticmethod
    def _scramble(v):
        """Protection look-up: 32-entry groups of a 256-byte table."""
        row = ((0x59, 0x59, 0x59, 0x59, 0x59, 0x49, 0x19, 0x09),
               (0x59, 0x59, 0x59, 0x59, 0x51, 0x41, 0x11, 0x01),
               (0x00, 0x10, 0x40, 0x50, 0x00, 0x00, 0x00, 0x00),
               (0x08, 0x18, 0x48, 0x58, 0x00, 0x00, 0x00, 0x00),
               (0x59, 0x59, 0x59, 0x59, 0x58, 0x48, 0x18, 0x08),
               (0x59, 0x59, 0x59, 0x59, 0x50, 0x40, 0x10, 0x00),
               (0x01, 0x11, 0x41, 0x51, 0x00, 0x00, 0x00, 0x00),
               (0x09, 0x19, 0x49, 0x59, 0x00, 0x00, 0x00, 0x00))
        if v < 8:
            return 0x59
        return row[((v >> 5) & 6) | ((v >> 4) & 1)][((v >> 1) & 4) | (v & 3)]

    def _update_prg(self):
        if self.sub == 1:
            self.set_prg32(self.regs[6] >> 2)
        else:
            x = self.ex[5]
            self.set_prg32((x & 1) | ((x >> 3) & 2))
            self.mirror_vh(x & 0x20)

    def read_low(self, addr):
        return self.ex[addr & 3] if addr >= 0x5800 else addr >> 8

    def cpu_write(self, addr, val):
        if 0x4800 <= addr < 0x5000 or 0x6800 <= addr < 0x7000:
            self.ex[5] = val
            self._update()
        elif 0x5000 <= addr < 0x5800:
            self.ex[4] = val
        elif 0x5800 <= addr < 0x6000:
            self.ex[addr & 3] = val ^ self._scramble(self.ex[4])
        elif addr >= 0x8000:
            super().cpu_write(addr, val)
            if self.sub != 1:
                self.mirror_vh(self.ex[5] & 0x20)


class Mapper215(_MMC3Outer):
    """UNL-8237 / 8237A."""
    ex_init = (0, 0x0F, 0, 7)
    _REG = ((0, 1, 2, 3, 4, 5, 6, 7), (0, 2, 6, 1, 7, 3, 4, 5),
            (0, 5, 4, 1, 7, 2, 6, 3), (0, 6, 3, 7, 5, 2, 4, 1),
            (0, 2, 5, 3, 6, 1, 7, 4)) + ((0, 1, 2, 3, 4, 5, 6, 7),) * 3
    _ADR = ((0, 1, 2, 3, 4, 5, 6, 7), (3, 2, 0, 4, 1, 5, 6, 7),
            (0, 1, 2, 3, 4, 5, 6, 7), (5, 0, 1, 2, 3, 7, 6, 4),
            (3, 1, 0, 5, 2, 4, 6, 7)) + ((0, 1, 2, 3, 4, 5, 6, 7),) * 3
    _PROT = {1: {6: 3}, 2: {4: 3, 5: 4}, 3: {3: 1, 5: 4, 6: 5},
             7: {3: 1, 4: 2, 5: 4, 6: 0x0F}}

    def _outer(self):
        o = (self.ex[1] & 3) << 5
        return o | ((self.ex[1] & 8) << 4) if self.sub == 1 else o

    def _update_prg(self):
        x0, x1 = self.ex[:2]
        if x0 & 0x80:
            o = self._outer() >> 1
            if x0 & 0x40:
                b = o | (x0 & 7) | ((x1 & 0x10) >> 1)
            else:
                b = o | (x0 & 0x0F)
            self._mode_prg(2 if x0 & 0x20 else 1, b)
        else:
            super()._update_prg()

    def _prg_bank(self, b):
        if self.ex[0] & 0x40:
            return self._outer() | (b & 0x0F) | (self.ex[1] & 0x10)
        return self._outer() | (b & 0x1F)

    def _chr_bank(self, b):
        x1 = self.ex[1]
        o = (x1 & 0x0E) << 7 if self.sub == 1 else (x1 & 0x0C) << 6
        if self.ex[0] & 0x40:
            return o | (b & 0x7F) | ((x1 & 0x20) << 2)
        return o | b

    def read_low(self, addr):
        if addr >= 0x5000:
            return 0x50 | self._PROT.get(self.ex[3] & 7, {}).get(addr & 7, 0)
        return addr >> 8

    def write_low(self, addr, val):
        i = {0x5000: 0, 0x5001: 1, 0x5002: 3, 0x5007: 2}.get(addr & 0xF007)
        if i is not None:
            self.ex[i] = val
            self._update()

    def write_reg(self, addr, val):
        s = self.ex[2] & 7
        a = self._ADR[s][((addr >> 12) & 6) | (addr & 1)]
        if a == 0:
            val = (val & 0xC0) | self._REG[s][val & 7]
        super().write_reg(0x8000 | ((a & 6) << 12) | (a & 1), val)


class Mapper219(_MMC3Outer):
    """UNL-A9746."""
    ex_init = (0, 0x20, 0)

    def _prg_bank(self, b):
        x0, x1 = self.ex[:2]
        m = 0x0F if x0 & 0x40 else 0x1F
        return (b & m) | ((((x0 << 4) & 0x10) | (x1 & 0x20)) & ~m)

    def _chr_bank(self, b):
        x0, x1 = self.ex[:2]
        m = 0x7F if x0 & 0x80 else 0xFF
        return (b & m) | ((((x0 << 4) & 0x80) | ((x1 << 3) & 0x100)) & ~m)

    def write_low(self, addr, val):
        if addr >= 0x5000:
            self.ex[addr & 1] = val
            self._update()

    def write_reg(self, addr, val):
        if addr >= 0xC000:
            super().write_reg(addr, val)
        elif not addr & 1:
            super().write_reg(addr, val)
            if addr & 2:
                self.ex[2] = val
        elif not self.ex[2] & 0x20:
            super().write_reg(addr, val)
        else:
            c, r = self.bank_select, self.regs
            if 0x08 <= c <= 0x1F:
                i = (c - 8) >> 2
                if c & 1:
                    r[i] = (r[i] & 0xF0) | ((val >> 1) & 0x0F)
                else:
                    r[i] = (r[i] & 0x0F) | ((val << 4) & 0xF0)
            elif 0x25 <= c <= 0x26:
                r[6 | (c & 1)] = (((val >> 5) & 1) | ((val >> 3) & 2)
                                  | ((val >> 1) & 4) | ((val << 1) & 8))
            self._update()


class Mapper238(MMC3):
    """Contra Fighter: MMC3 plus a small protection table."""
    _LUT = (0x00, 0x02, 0x02, 0x03)

    def __init__(self, rom):
        self.prot = 0
        super().__init__(rom)

    def cpu_read(self, addr):
        if 0x4020 <= addr < 0x8000:
            return self.prot
        return super().cpu_read(addr)

    def cpu_write(self, addr, val):
        if 0x4020 <= addr < 0x8000:
            self.prot = self._LUT[val & 3]
        else:
            super().cpu_write(addr, val)


class Mapper245(MMC3):
    """Waixing: CHR register bit 1 selects the 512K PRG half."""

    def _prg_bank(self, b):
        r = self.regs[2 if self.bank_select & 0x80 else 0]
        return (b & 0x3F) | ((r & 2) << 5)

    def _update_chr(self):
        if self.rom.has_chr_ram:
            # 8K of CHR-RAM: only the 4K halves can be exchanged.
            inv = 1 if self.bank_select & 0x80 else 0
            self.set_chr4(0, inv)
            self.set_chr4(1, 1 - inv)
        else:
            super()._update_chr()

    def _chr_bank(self, b):
        return b & 7


class Mapper249(_MMC3Outer):
    """Waixing FS-series security board: scrambled bank bits."""
    _CHR = ((2, 3, 4, 5, 6, 7), (5, 6, 7, 4, 3, 2), (3, 7, 6, 2, 4, 5),
            (4, 5, 7, 6, 2, 3), (3, 4, 2, 5, 7, 6), (2, 3, 7, 4, 5, 6),
            (6, 7, 2, 3, 4, 5), (5, 4, 3, 2, 6, 7))
    _PRG = ((1, 2, 3, 4), (2, 1, 4, 3), (4, 3, 1, 2), (3, 4, 2, 1))

    @staticmethod
    def _wire(lines, v):
        out = 0
        for i, n in enumerate(lines):
            out |= ((v >> n) & 1) << i
        return out

    def _prg_bank(self, b):
        b &= 0xFF
        x = self.ex[0] & 3
        if x == 2 and b >= 0x20:
            b -= 0x20
            return (b & 3) | (self._wire(self._CHR[2], b) << 2)
        return (b & 0xE1) | (self._wire(self._PRG[x], b) << 1)

    def _chr_bank(self, b):
        return (b & 3) | (self._wire(self._CHR[self.ex[0] & 7], b) << 2)

    def write_low(self, addr, val):
        if addr >= 0x5000:
            self.ex[0] = val
            self._update()


class Mapper250(MMC3):
    """Nitra (Time Diver Avenger): data on A0-A7, register select on A10."""

    def write_reg(self, addr, val):
        super().write_reg((addr & 0xE000) | ((addr >> 10) & 1), addr & 0xFF)


class Mapper254(MMC3):
    """Pikachu Y2K: RAM reads are XOR-ed until $8000 is written."""

    def __init__(self, rom):
        self.unlocked = False
        self.xor = 0
        super().__init__(rom)

    def cpu_read(self, addr):
        v = super().cpu_read(addr)
        if 0x6000 <= addr < 0x8000 and not self.unlocked:
            v ^= self.xor
        return v

    def write_reg(self, addr, val):
        if addr == 0x8000:
            self.unlocked = True
        elif addr == 0xA001:
            self.xor = val
        super().write_reg(addr, val)


class SuperHeroes262(MMC3):
    """Mapper 262: Street Heroes (four-screen, 512K CHR + 8K CHR-RAM)."""

    def __init__(self, rom):
        self.reg = 0
        self.dip = 0
        super().__init__(rom)
        self.four_screen = True
        self.nt = list(self._ci)
        self._mirroring = "four-screen"
        self.add_chr_ram(8192)
        self._update()

    def _update_chr(self):
        inv = 4 if (self.bank_select & 0x80) else 0
        for i, b in enumerate(self._chr_banks()):
            slot = i ^ inv
            if self.reg & 0x40:
                self.set_chr_ram1(slot, slot)
            else:
                bit = (8, 4, 1, 2)[slot >> 1]
                self.set_chr1(slot, b | (0x100 if self.reg & bit else 0))

    def read_low(self, addr):
        return self.dip if addr == 0x4100 else addr >> 8

    def write_low(self, addr, val):
        if addr == 0x4100:
            self.reg = val
            self._update()

    def button_reset(self):
        self.dip ^= 0xFF


# --- J.Y. Company ASIC ----------------------------------------------------------

class JY(Mapper):
    """Mappers 35, 90, 209 and 211."""
    needs_cpu_clock = True

    def __init__(self, rom):
        super().__init__(rom)
        self.ext_nt = rom.header.mapper != 90
        self.mode = [0, 0, 0, 0]
        self.p = [0] * 4
        self.c = [0] * 8
        self.n = [0] * 4
        self.latches = [0, 4]
        self.mul = [0, 0]
        self.adder = 0
        self.scratch = 0
        self.irq_ctl = 0
        self.irq_on = False
        self.prescaler = 0
        self.count = 0
        self.irq_xor = 0
        self._update()

    @staticmethod
    def _rev7(v):
        return int(f"{v & 0x7F:07b}"[::-1], 2)

    def _update(self):
        m = self.mode
        p = self.p
        o = (m[3] << 5) & ~0x3F
        last = p[3] if m[0] & 4 else 0xFF
        k = m[0] & 3
        if k == 0:
            self.set_prg32((last & 0x0F) | (o >> 2))
            six = (p[3] << 2) | 3
        elif k == 1:
            self.set_prg16(0, (p[1] & 0x1F) | (o >> 1))
            self.set_prg16(1, (last & 0x1F) | (o >> 1))
            six = (p[3] << 1) | 1
        else:
            f = self._rev7 if k == 3 else int
            for i, b in enumerate((p[0], p[1], p[2], last)):
                self.set_prg8(i, (f(b) & 0x3F) | o)
            six = f(p[3])
        if m[0] & 0x80:
            self.set_prg6((six & 0x3F) | o)
        else:
            self.prg6 = None
        self._update_chr()
        self._update_nt()

    def _chr_outer(self):
        m3 = self.mode[3]
        if m3 & 0x20:
            return 0x1FF, (m3 << 6) & 0x600
        return 0x0FF, ((m3 << 8) & 0x100) | ((m3 << 6) & 0x600)

    def _update_chr(self):
        c = self.c
        a, o = self._chr_outer()
        k = self.mode[0] & 0x18
        if k == 0:
            self.set_chr8((c[0] & (a >> 3)) | (o >> 3))
        elif k == 8:
            four = self.mode[3] & 0x80
            for h in (0, 1):
                i = (self.latches[h] if four else h * 4)
                self.set_chr4(h, (c[i] & (a >> 2)) | (o >> 2))
        elif k == 0x10:
            for i in range(4):
                self.set_chr2(i, (c[i * 2] & (a >> 1)) | (o >> 1))
        else:
            for i in range(8):
                self.set_chr1(i, (c[i] & a) | o)
        if self.rom.has_chr_ram:
            self.chr_writable = True

    def _update_nt(self):
        m = self.mode
        if self.ext_nt and (m[0] & 0x20 or m[1] & 8):
            a, o = self._chr_outer()
            pages = []
            for v in self.n:
                rom_page = ((v & 0x80) ^ (m[2] & 0x80)) or m[0] & 0x40
                if m[0] & 0x20 and rom_page and not self.rom.has_chr_ram:
                    pages.append(self.chr_page_copy((v & a) | o))
                else:
                    pages.append(self._ci[v & 1])
            self.nt = pages
        else:
            self._mirroring = ""
            self.mirror4(m[1])

    def read_low(self, addr):
        if addr < 0x5000:
            return addr >> 8
        if addr & 0x3FF == 0 and addr != 0x5800:
            return (addr >> 8) & 0x3F
        if addr & 0x800:
            r = addr & 3
            t = self.mul[0] * self.mul[1]
            return (t & 0xFF, t >> 8, self.adder, self.scratch)[r]
        return addr >> 8

    def write_low(self, addr, val):
        if addr < 0x5000:
            return
        r = addr & 3
        if r < 2:
            self.mul[r] = val
        elif r == 2:
            self.adder = (self.adder + val) & 0xFF
        else:
            self.scratch = val
            self.adder = 0

    def write_reg(self, addr, val):
        base = addr & 0xF000
        if base == 0xC000:
            r = addr & 7
            if r == 0:
                self.irq_on = bool(val & 1)
                if not self.irq_on:
                    self.prescaler = 0
                    self.irq_pending = False
            elif r == 1:
                self.irq_ctl = val
            elif r == 2:
                self.irq_on = False
                self.prescaler = 0
                self.irq_pending = False
            elif r == 3:
                self.irq_on = True
            elif r == 4:
                self.prescaler = val ^ self.irq_xor
            elif r == 5:
                self.count = val ^ self.irq_xor
            elif r == 6:
                self.irq_xor = val
            return
        if addr & 0x800:
            return
        if base == 0x8000:
            self.p[addr & 3] = val
        elif base == 0x9000:
            i = addr & 7
            self.c[i] = (self.c[i] & 0xFF00) | val
        elif base == 0xA000:
            i = addr & 7
            self.c[i] = (self.c[i] & 0x00FF) | (val << 8)
        elif base == 0xB000:
            i = addr & 3
            if addr & 4:
                self.n[i] = (self.n[i] & 0x00FF) | (val << 8)
            else:
                self.n[i] = (self.n[i] & 0xFF00) | val
        elif base == 0xD000:
            self.mode[addr & 3] = val
        else:
            return
        self._update()

    def _irq_clock(self, n):
        if not self.irq_on:
            return
        m = 7 if self.irq_ctl & 4 else 0xFF
        d = self.irq_ctl & 0xC0
        if d not in (0x40, 0x80):
            return
        step = 1 if d == 0x40 else -1
        for _ in range(n):
            lo = (self.prescaler + step) & m
            self.prescaler = (self.prescaler & ~m) | lo
            if lo == (0 if step > 0 else m):
                if not self.irq_ctl & 8:
                    self.count = (self.count + step) & 0xFF
                if self.count == (0 if step > 0 else 0xFF):
                    self.irq_pending = True

    def cpu_clock(self, cycles):
        if self.irq_on and not self.irq_ctl & 3:
            self._irq_clock(cycles)

    def scanline_tick(self):
        k = self.irq_ctl & 3
        if k == 1:
            self._irq_clock(8)
        elif k == 2:
            self._irq_clock(170)

    def ppu_read(self, addr):
        v = self.chr[self.chr_map[addr >> 10] | (addr & 0x3FF)]
        if self.mode[3] & 0x80 and (self.mode[0] & 0x18) == 8:
            t = addr & 0x0FF8
            if t in (0x0FD8, 0x0FE8):
                h = addr >> 12
                new = (h << 2) | (2 if t == 0x0FE8 else 0)
                if self.latches[h] != new:
                    self.latches[h] = new
                    self._update_chr()
        return v


# --- Boards that combine two or three ASICs ------------------------------------

class Huang14(Mapper):
    """Mappers 14 (SL-1632) and 116 (SL-12): VRC2 + MMC3 (+ MMC1)."""

    def __init__(self, rom):
        super().__init__(rom)
        self.sl12 = rom.header.mapper == 116
        self.sel = 1 if self.sl12 else 0
        self.vprg = [0, 0]
        self.vchr = [0xFF if self.sl12 else 0] * 8
        self.vmir = 0
        self.bank_select = 0
        self.regs = [0, 2, 4, 5, 6, 7, 0, 1]
        self.mmir = 0
        self.irq_latch = 0
        self.irq_counter = 0
        self.irq_reload = False
        self.irq_enable = False
        self.one = [0x0C, 0, 0, 0]
        self.shift = 0x10
        self._update()

    def _chr(self, slot, b):
        if self.sl12:
            b |= (self.sel << 6) & 0x100
        else:
            b |= self._hi14(slot)
        self.set_chr1(slot, b)

    def _hi14(self, slot):
        s = self.sel
        return ((s << 5) if not slot & 4 else (s << 3) if not slot & 2
                else (s << 1)) & 0x100

    def _update(self):
        if self.sl12 and self.sel & 2:
            c, c0, c1, p = self.one
            p >>= 1 if self.header.submapper == 2 else 0
            p &= 0x0F
            m = (c >> 2) & 3
            if m < 2:
                self.set_prg32(p >> 1)
            elif m == 2:
                self.set_prg16(0, 0)
                self.set_prg16(1, p)
            else:
                self.set_prg16(0, p)
                self.set_prg16(1, 0x0F)
            if not c & 0x10:
                c0, c1 = c0 & 0x1E, c0 | 1
            hi = (self.sel << 4) & 0x40
            self.set_chr4(0, c0 | hi)
            self.set_chr4(1, c1 | hi)
            self.mirroring = ("one-screen-lo", "one-screen-hi",
                              "vertical", "horizontal")[c & 3]
        elif self.sel & (1 if self.sl12 else 2):
            r = self.regs
            b = [r[6], r[7], -2, -1]
            if self.bank_select & 0x40:
                b[0], b[2] = b[2], b[0]
            for i in range(4):
                self.set_prg8(i, b[i] if b[i] < 0 else b[i] & 0x3F)
            inv = 4 if self.bank_select & 0x80 else 0
            for i, x in enumerate((r[0] & 0xFE, r[0] | 1, r[1] & 0xFE, r[1] | 1,
                                   r[2], r[3], r[4], r[5])):
                self._chr(i ^ inv, x)
            self.mirror_vh(self.mmir & 1)
        else:
            for i, x in enumerate((self.vprg[0], self.vprg[1], -2, -1)):
                self.set_prg8(i, x)
            for i in range(8):
                self._chr(i, self.vchr[i])
            self.mirror_vh(self.vmir & 1)

    def write_low(self, addr, val):
        if self.sl12 and addr & 0x100:
            old = self.sel
            self.sel = val
            if (old ^ val) & 3 and val & 2 and self.header.submapper != 1:
                self.shift = 0x10
                self.one[0] |= 0x0C
            self._update()

    def write_reg(self, addr, val):
        if not self.sl12 and addr == 0xA131:
            self.sel = val
            self._update()
            return
        if self.sl12 and self.sel & 2:
            if val & 0x80:
                self.shift = 0x10
                self.one[0] |= 0x0C
            else:
                done = self.shift & 1
                self.shift = (self.shift >> 1) | ((val & 1) << 4)
                if done:
                    self.one[(addr >> 13) & 3] = self.shift
                    self.shift = 0x10
        elif self.sel & (1 if self.sl12 else 2):
            a = addr & 0xE001
            if a == 0x8000:
                self.bank_select = val
            elif a == 0x8001:
                self.regs[self.bank_select & 7] = val
            elif a == 0xA000:
                self.mmir = val
            elif a == 0xC000:
                self.irq_latch = val
            elif a == 0xC001:
                self.irq_reload = True
                self.irq_counter = 0
            elif a >= 0xE000:
                self.irq_enable = bool(a & 1)
                if not self.irq_enable:
                    self.irq_pending = False
        else:
            base = addr & 0xF000
            r = addr & 3
            if base == 0x8000:
                self.vprg[0] = val & 0x1F
            elif base == 0x9000:
                self.vmir = val
            elif base == 0xA000:
                self.vprg[1] = val & 0x1F
            elif base <= 0xE000:
                i = ((base - 0xB000) >> 11) | (r >> 1)
                if r & 1:
                    self.vchr[i] = (self.vchr[i] & 0x0F) | ((val & 0x0F) << 4)
                else:
                    self.vchr[i] = (self.vchr[i] & 0xF0) | (val & 0x0F)
        self._update()

    def scanline_tick(self):
        if (self.sel & 3) == 1 if self.sl12 else self.sel & 2:
            MMC3.scanline_tick(self)


class VRC4Clone(VRC4):
    """Mappers 183 (Shui Guan Pipe), 222, 252 and 253 (Waixing VRC4)."""

    def __init__(self, rom):
        self.num = rom.header.mapper
        super().__init__(rom)
        self.pins = ((0,), (1,)) if self.num == 222 else ((2,), (3,))
        self.ram_mask = 0xFE
        self.ram_match = 0x06 if self.num == 252 else 0x04
        self.halt = False
        self.pend222 = False
        self.pre222 = 0
        if self.num in (252, 253):
            self.add_chr_ram(2048)
        elif self.num == 183:
            self.set_prg6(0)
        self._update_chr()

    def _update_chr(self):
        if not hasattr(self, "ram_mask"):
            return
        for i, c in enumerate(self.chr_regs):
            if self.num in (252, 253) and (c & self.ram_mask) == self.ram_match:
                self.set_chr_ram1(i, c)
            else:
                self.set_chr1(i, c)

    def cpu_write(self, addr, val):
        if self.num == 183 and 0x6000 <= addr < 0x8000:
            self.set_prg6(addr & 0xFF)
            return
        super().cpu_write(addr, val)

    def write_reg(self, addr, val):
        if self.num == 222:
            if addr >= 0xF000:
                r = addr & 3
                if r == 0:
                    self.halt = False
                elif r == 1:
                    self.irq_pending = False
                    if not self.halt:
                        self.irq_counter = val
                elif r == 2:
                    self.halt = True
                return
            if addr >= 0xB000:
                if addr & 1:
                    return
                super().write_reg(addr, val)
                super().write_reg(addr | 1, val >> 4)
                self._update_chr()
                return
            if addr & 0xF000 == 0x9000:
                self.mirror_vh(val & 1)
                return
        super().write_reg(addr, val)
        self._update_chr()

    def ppu_write(self, addr, val):
        if self.num in (252, 253):
            hit = {0x88: (0xFC, 0x4C), 0xC2: (0xFE, 0x7C),
                   0xC8: (0xFE, 0x04)}.get(self.chr_regs[addr >> 10])
            if hit:
                self.ram_mask, self.ram_match = hit
                self._update_chr()
        super().ppu_write(addr, val)

    def cpu_clock(self, cycles):
        if self.num != 222:
            super().cpu_clock(cycles)
            return
        if self.irq_pending:
            self.pre222 = 0
            return
        old = self.pre222
        self.pre222 = (old + cycles) & 0xFF
        if self.halt and (old ^ 0x40) & 0x40 and self.pre222 & 0x40:
            lo = (self.irq_counter & 0x0F) + 1
            hi = self.irq_counter >> 4
            if lo == 0x0F:
                hi += 1
                if hi == 0x0F:
                    self.irq_pending = True
            self.irq_counter = ((hi & 0x0F) << 4) | (lo & 0x0F)


_MAPPER_TABLE = {
    0: NROM, 1: MMC1, 2: UxROM, 3: CNROM, 4: MMC3, 5: MMC5, 6: FFE, 7: AxROM,
    8: FFE, 9: MMC2, 10: MMC4, 11: ColorDreams, 12: Mapper12, 13: CPROM,
    14: Huang14, 15: Mapper15, 16: BandaiFCG, 17: FFE, 18: JalecoSS88006,
    19: Namco163, 20: FDS, 21: VRC4, 22: VRC4, 23: VRC4, 24: VRC6, 25: VRC4,
    26: VRC6, 27: Mapper27, 28: Action53, 29: Mapper29, 30: UNROM512, 31: NSF,
    32: IremG101, 33: TaitoTC0190, 34: Mapper34, 35: JY, 36: TXCChip,
    37: MMC3Multi37, 38: Mapper38, 40: Mapper40, 41: Mapper41, 42: Mapper42,
    43: Mapper43, 44: Mapper44, 45: Mapper45, 46: Mapper46, 47: MMC3Multi47,
    48: TaitoTC0690, 49: Mapper49, 50: Mapper50, 51: Mapper51, 52: Mapper52,
    53: Mapper53, 56: KS202, 57: Mapper57, 58: Mapper58, 59: Mapper59,
    60: Mapper60, 61: Mapper61, 62: Mapper62, 63: Mapper63, 64: RAMBO1,
    65: IremH3001, 66: GxROM, 67: Sunsoft3, 68: Sunsoft4, 69: FME7,
    70: Bandai74161, 71: Camerica, 72: JalecoJF17, 73: VRC3, 74: _MMC3ChrRam,
    75: VRC1, 76: Namco3446, 77: Irem77, 78: Irem78, 79: NINA0306,
    80: TaitoX1005, 81: Mapper81, 82: TaitoX1017, 83: YokoVRC,
    85: VRC7, 86: JalecoJF13, 87: Jaleco87, 88: Namco88, 89: Sunsoft89,
    90: JY, 91: Mapper91, 92: JalecoJF19, 93: Sunsoft93, 94: UN1ROM,
    95: Namco3425, 96: Mapper96, 97: IremTAMS1, 99: VsSystem, 101: Mapper101,
    103: Mapper103, 104: Mapper104, 105: NESEvent, 106: Mapper106,
    107: Mapper107, 108: Mapper108, 111: Cheapocabra, 112: Mapper112,
    113: NINA113, 114: Mapper114, 115: Mapper115, 116: Huang14,
    117: Mapper117, 118: TxSROM, 119: TQROM, 120: Mapper120, 121: Mapper121,
    122: Mapper122, 123: Mapper123, 125: Mapper125, 126: Mapper126,
    132: TXCChip, 133: SA72008, 134: Mapper134, 136: TXCChip, 137: Sachen8259,
    138: Sachen8259, 139: Sachen8259, 140: Jaleco140, 141: Sachen8259,
    142: KS202, 143: TCA01, 144: Mapper144, 145: SA72007, 146: NINA0306,
    147: TXCChip, 148: SA0037, 149: SA0036, 150: Sachen374N, 151: Mapper151,
    152: Bandai152, 153: BandaiFCG, 154: Namco154, 155: MMC1A, 156: Mapper156,
    157: BandaiFCG, 158: Tengen037, 159: BandaiFCG, 160: SA009,
    162: Waixing163, 163: Waixing163, 164: Waixing163, 165: Mapper165,
    166: Subor, 167: Subor, 168: RacerMate, 170: Mapper170, 172: TXCChip,
    173: TXCChip, 174: Mapper174, 175: Mapper175, 176: Mapper176,
    177: Mapper177, 178: Mapper178, 180: UNROM180, 181: Mapper181,
    182: Mapper182, 183: VRC4Clone, 184: Sunsoft1, 185: CNROM185,
    186: StudyBox186, 187: Mapper187, 188: Karaoke, 189: Mapper189,
    190: Mapper190, 191: Mapper191, 192: _MMC3ChrRam, 193: Mapper193,
    194: _MMC3ChrRam, 195: Mapper195, 196: Mapper196, 197: Mapper197,
    198: Waixing198, 199: Waixing198, 200: Mapper200, 201: Mapper201,
    202: Mapper202, 203: Mapper203, 204: Mapper204, 205: Mapper205,
    206: Namco108, 207: TaitoX1005, 208: Mapper208, 209: JY, 210: Namco163,
    211: JY, 212: Mapper212, 213: Mapper213, 214: Mapper214, 215: Mapper215,
    216: Mapper216, 217: Mapper217, 218: MagicFloor, 219: Mapper219, 221: Mapper221,
    222: VRC4Clone, 225: Mapper225, 226: Mapper226, 227: Mapper227,
    228: Mapper228, 229: Mapper229, 230: Mapper230, 231: Mapper231,
    232: Camerica232, 233: Mapper233, 234: Maxi15, 235: Mapper235,
    236: Mapper236, 237: Mapper237, 238: Mapper238, 239: Mapper239,
    240: Mapper240, 241: Mapper241, 242: Mapper242, 243: Sachen374N,
    244: Mapper244, 245: Mapper245, 246: Mapper246, 249: Mapper249,
    250: Mapper250, 252: VRC4Clone, 253: VRC4Clone, 254: Mapper254,
    255: Mapper225, 262: SuperHeroes262,
}


def make_mapper(rom):
    """Build the mapper, degrading to NROM if a board model trips over junk."""
    cls = _MAPPER_TABLE.get(rom.header.mapper)
    if cls is None:
        return NROM(rom)
    try:
        return cls(rom)
    except Exception:
        mapper = NROM(rom)
        mapper.fallback_from = cls.__name__
        return mapper


# =============================================================================
#  PPU & APU — picture + native 2A03 audio synthesis (no audio files)
# =============================================================================

AUDIO_FILES = False
AUDIO_ENABLED = True
SAMPLE_RATE = 48000

_PATTERN_ROW_CACHE = {}
_IDENTITY_TRANSLATION = bytes(range(256))


def _decode_pattern_row(lo, hi):
    """Expand two NES bitplanes once, then reuse the eight decoded pixels."""
    key = (lo << 8) | hi
    row = _PATTERN_ROW_CACHE.get(key)
    if row is None:
        row = bytes(
            ((lo >> bit) & 1) | (((hi >> bit) & 1) << 1)
            for bit in range(7, -1, -1)
        )
        if len(_PATTERN_ROW_CACHE) >= 8192:
            _PATTERN_ROW_CACHE.clear()
        _PATTERN_ROW_CACHE[key] = row
    return row


_GREYSCALE = bytes(i & 0x30 for i in range(256))
_ZERO8 = bytes(8)
_ZERO256 = bytes(256)
_TILE_ROWS = {}         # (lo, hi, palette) -> eight 4-bit background pixels


class PPU:
    """Scanline PPU driven by the real loopy v/t/x scroll registers.

    Each visible line is rendered at its start from the current v (so mid-frame
    $2005/$2006 splits, MMC3 IRQ splits and sprite-0 splits land on the right
    line); dot-256/257 increments and t->v copies happen in end_line().
    """

    def __init__(self, mapper, timing=NTSC_TIMING):
        self.mapper = mapper
        self.timing = timing
        self.apu = None
        self.cpu = None
        self.palette = bytearray(32)
        self.oam = bytearray(256)
        self.framebuffer = bytearray(256 * 240)
        self.scanline = 0
        self.frame = 0
        self.ctrl = 0
        self.mask = 0
        self.emphasis = 0
        self.status = 0
        self.oam_addr = 0
        self.v = 0
        self.t = 0
        self.x = 0
        self.w = 0
        self.buffer = 0
        self.open_bus = 0
        self.nmi = False
        self.odd_frame = False
        self.hit_cycle = -1.0
        # CPU cycle at which the vblank flag rises / clears (dot 1 of the
        # vblank and pre-render lines).  $2002 reads resolve these lazily so
        # a read in the instruction that straddles the line edge is exact.
        self._vbl_at = -1.0
        self._vbl_clr_at = -1.0
        self._bg_key = None
        self._bg_xlat = None
        self._half_cache = {}
        self._spr_dirty = True
        self._spr_lines = None
        self._fetch_hook = mapper.set_fetch if mapper.split_chr else None
        self._ovf_dirty = True
        self._ovf_counts = None
        init = [0x09,0x01,0x00,0x01,0x00,0x02,0x02,0x0D,
                0x08,0x10,0x08,0x24,0x00,0x00,0x04,0x2C,
                0x09,0x01,0x34,0x03,0x00,0x04,0x00,0x14,
                0x00,0x00,0x00,0x05,0x00,0x00,0x00,0x00]
        for i, v in enumerate(init):
            self.palette[i] = v
        # Warm the frame so the very first blit is not uninitialised noise.
        self.framebuffer[:] = bytes((self.palette[0] & 0x3F,)) * (256 * 240)

    def reset(self):
        """Reset button: the 2C02 clears PPUCTRL, PPUMASK and the w latch."""
        self.ctrl = 0
        self.mask = 0
        self.emphasis = 0
        self.w = 0
        self.t = 0
        self.x = 0
        self.buffer = 0
        self.odd_frame = False
        self.hit_cycle = -1.0
        self._ovf_dirty = True
        self._spr_dirty = True

    # -- PPU address space -----------------------------------------------------
    def ppu_read(self, addr):
        addr &= 0x3FFF
        if addr < 0x2000:
            return self.mapper.ppu_read(addr)
        if addr < 0x3F00:
            return self.mapper.nt[(addr >> 10) & 3][addr & 0x3FF]
        a = addr & 0x1F
        if (a & 0x13) == 0x10:
            a &= 0x0F
        return self.palette[a] & 0x3F

    def ppu_write(self, addr, val):
        addr &= 0x3FFF
        if addr < 0x2000:
            self.mapper.ppu_write(addr, val)
        elif addr < 0x3F00:
            self.mapper.nt[(addr >> 10) & 3][addr & 0x3FF] = val
        else:
            a = addr & 0x1F
            if (a & 0x13) == 0x10:
                a &= 0x0F
            self.palette[a] = val & 0x3F

    # -- CPU-visible registers ---------------------------------------------------
    def reg_read(self, reg):
        reg &= 7
        if reg == 2:
            self._sync_status()
            v = (self.status & 0xE0) | (self.open_bus & 0x1F)
            self.status &= 0x7F
            self.w = 0
            self.open_bus = v
            return v
        if reg == 4:
            v = self.oam[self.oam_addr]
            if (self.oam_addr & 3) == 2:
                v &= 0xE3
            self.open_bus = v
            return v
        if reg == 7:
            addr = self.v & 0x3FFF
            if addr < 0x3F00:
                ret = self.buffer
                self.buffer = self.ppu_read(addr)
            else:
                ret = (self.ppu_read(addr) & 0x3F) | (self.open_bus & 0xC0)
                self.buffer = self.ppu_read(addr - 0x1000)
            self._set_v((self.v + (32 if (self.ctrl & 4) else 1)) & 0x7FFF)
            self.open_bus = ret
            return ret
        return self.open_bus

    def status_change(self):
        """CPU cycle of the next $2002 change already known to be coming."""
        due = 1e18
        for t in (self.hit_cycle, self._vbl_at, self._vbl_clr_at):
            if 0 <= t < due:
                due = t
        return due

    def _sync_status(self):
        if self.cpu is None:
            return
        # Register reads land on the last cycle of LDA/BIT/LDX abs.
        now = self.cpu.cycles + 3
        if self._vbl_at >= 0 and now >= self._vbl_at:
            self.status |= 0x80
            self._vbl_at = -2.0
        if self._vbl_clr_at >= 0 and now >= self._vbl_clr_at:
            self.status &= 0x1F
            self.hit_cycle = -1.0
            self._vbl_clr_at = -1.0
        if self.hit_cycle >= 0 and now >= self.hit_cycle:
            self.status |= 0x40
            self.hit_cycle = -1.0

    def reg_write(self, reg, val):
        reg &= 7
        self.open_bus = val
        if reg == 0:
            self._sync_status()
            old = self.ctrl
            self.ctrl = val
            self.t = (self.t & 0x73FF) | ((val & 3) << 10)
            if (old ^ val) & 0x20:
                self._ovf_dirty = True
                self._spr_dirty = True
            if (val & 0x80) and not (old & 0x80) and (self.status & 0x80) \
                    and self.cpu is not None:
                self.cpu.pending_nmi = True
        elif reg == 1:
            if (self.mask & 0x18) and not (val & 0x18):
                self.hit_cycle = -1.0
            self.mask = val
            e = (val >> 5) & 7
            if self.timing.emph_swap:
                # 2C07 / UA6538: red and green emphasis lines are swapped.
                e = (e & 4) | ((e & 1) << 1) | ((e >> 1) & 1)
            self.emphasis = e
        elif reg == 3:
            self.oam_addr = val
        elif reg == 4:
            self.oam[self.oam_addr] = val
            self.oam_addr = (self.oam_addr + 1) & 0xFF
            self._ovf_dirty = True
            self._spr_dirty = True
        elif reg == 5:
            if self.w == 0:
                self.t = (self.t & 0x7FE0) | (val >> 3)
                self.x = val & 7
                self.w = 1
            else:
                self.t = (self.t & 0x0C1F) | ((val & 7) << 12) | ((val & 0xF8) << 2)
                self.w = 0
        elif reg == 6:
            if self.w == 0:
                self.t = (self.t & 0x00FF) | ((val & 0x3F) << 8)
                self.w = 1
            else:
                self.t = (self.t & 0x7F00) | val
                self._set_v(self.t)
                self.w = 0
        elif reg == 7:
            self.ppu_write(self.v & 0x3FFF, val)
            self._set_v((self.v + (32 if (self.ctrl & 4) else 1)) & 0x7FFF)

    def _set_v(self, v):
        # Outside rendering, PPUADDR/PPUDATA traffic drives A12 directly.
        if (v & 0x1000) and not (self.v & 0x1000) and not (self.mask & 0x18):
            self.mapper.a12_rise()
        self.v = v

    def oam_dma_write(self, data):
        a = self.oam_addr
        self.oam[a:256] = data[:256 - a]
        self.oam[0:a] = data[256 - a:256]
        self._ovf_dirty = True
        self._spr_dirty = True

    def oam_dma_page(self, data):
        self.oam_dma_write(data)

    # -- rendering -----------------------------------------------------------------
    def _bg_table(self):
        """Translate table: 4-bit background pixel -> master palette index."""
        key = bytes(self.palette[:16])
        if key != self._bg_key:
            t = bytearray(256)
            for i in range(16):
                t[i] = key[i if i & 3 else 0] & 0x3F
            self._bg_key = key
            self._bg_xlat = bytes(t)
        return self._bg_xlat

    def _half_row(self, tiles, attrs, bottom, pt, state):
        """256 background pixels (palette << 2 | colour) of one nametable row."""
        key = (tiles, attrs, bottom, pt, state)
        row = self._half_cache.get(key)
        if row is not None:
            return row
        mapper = self.mapper
        chr_mem = mapper.chr
        cm = mapper.chr_map
        decoded = _TILE_ROWS
        out = []
        for cx in range(32):
            a = pt | (tiles[cx] << 4)
            a = cm[a >> 10] | (a & 0x3FF)
            k = ((chr_mem[a] << 10) | (chr_mem[a | 8] << 2)
                 | ((attrs[cx >> 2] >> (bottom | (cx & 2))) & 3))
            t = decoded.get(k)
            if t is None:
                pal = (k & 3) << 2
                t = bytes(p and p | pal for p in
                          _decode_pattern_row(k >> 10, (k >> 2) & 0xFF))
                decoded[k] = t
            out.append(t)
        row = b"".join(out)
        if len(self._half_cache) >= 4096:
            self._half_cache.clear()
        self._half_cache[key] = row
        return row

    def _background_fast(self, pt):
        """One visible background line for mappers with plain CHR banking."""
        mapper = self.mapper
        v = self.v
        vers = mapper.chr_vers
        h = (pt >> 12) << 2
        m0, m1, m2, m3 = mapper.chr_map[h:h + 4]
        state = (m0, m1, m2, m3, vers[m0 >> 10], vers[m1 >> 10],
                 vers[m2 >> 10], vers[m3 >> 10])
        o = v & 0x3E0
        ao = 0x3C0 | ((v >> 4) & 0x38)
        bottom = (v >> 4) & 4
        n = (v >> 10) & 3
        page = mapper.nt[n]
        line = self._half_row(bytes(page[o:o + 32]), bytes(page[ao:ao + 8]),
                              bottom, pt, state)
        x = ((v & 0x1F) << 3) | self.x
        if x:
            page = mapper.nt[n ^ 1]
            line = (line[x:] + self._half_row(
                bytes(page[o:o + 32]), bytes(page[ao:ao + 8]),
                bottom, pt, state)[:x])
        return line

    def _background_tiles(self, pt):
        """Tile-by-tile fetches for boards that watch or alter each access."""
        mapper = self.mapper
        v = self.v
        fine_y = pt & 7
        nt = mapper.nt
        read = mapper.ppu_read
        ext = mapper.ext_attr if mapper.exram_mode == 1 else None
        nt_fetch = mapper.nt_fetch
        decoded = _TILE_ROWS
        out = []
        for _ in range(33):
            page = nt[(v >> 10) & 3]
            off = v & 0x3FF
            if nt_fetch is not None:
                nt_fetch(v)
            tile = page[off]
            if ext is None:
                at = page[0x3C0 | ((v >> 4) & 0x38) | ((v >> 2) & 7)]
                pal = (at >> (((v >> 4) & 4) | (v & 2))) & 3
                a = pt | (tile << 4)
                k = (read(a) << 10) | (read(a | 8) << 2) | pal
            else:
                lo, hi, pal = ext(off, tile, fine_y)
                k = (lo << 10) | (hi << 2) | pal
            t = decoded.get(k)
            if t is None:
                pal <<= 2
                t = bytes(p and p | pal for p in
                          _decode_pattern_row(k >> 10, (k >> 2) & 0xFF))
                decoded[k] = t
            out.append(t)
            if (v & 0x1F) == 31:
                v = (v & 0x7FE0) ^ 0x0400
            else:
                v += 1
        fx = self.x
        return b"".join(out)[fx:fx + 256]

    def _render_line(self, y, start):
        mapper = self.mapper
        mask = self.mask
        ctrl = self.ctrl
        hook = self._fetch_hook
        large = ctrl & 0x20
        bg_on = mask & 0x08
        sp_on = mask & 0x10
        if bg_on:
            if hook is not None:
                hook(0, large)
            pt = (0x1000 if ctrl & 0x10 else 0) | ((self.v >> 12) & 7)
            if mapper.plain_chr and mapper.exram_mode != 1:
                line = self._background_fast(pt)
            else:
                line = self._background_tiles(pt)
            if not mask & 0x02:
                line = _ZERO8 + line[8:]
        else:
            line = _ZERO256
        out = line.translate(self._bg_table())
        if sp_on:
            lines = self._sprite_lines()
            if lines[y]:
                out = bytearray(out)
                self._render_sprites(y, start, out, line, bool(bg_on), large,
                                     hook, lines[y])
        if mask & 0x01:
            out = out.translate(_GREYSCALE)
        base = y << 8
        self.framebuffer[base:base + 256] = out
        if hook is not None:
            hook(2, large)

    def _sprite_lines(self):
        """Up to eight OAM offsets for each visible line, in priority order."""
        if self._spr_dirty:
            h = 16 if (self.ctrl & 0x20) else 8
            lines = [[] for _ in range(240)]
            oam = self.oam
            for i in range(0, 256, 4):
                top = oam[i] + 1
                if top < 240:
                    for row in lines[top:top + h]:
                        if len(row) < 8:
                            row.append(i)
            self._spr_lines = lines
            self._spr_dirty = False
        return self._spr_lines

    def _render_sprites(self, y, start, out, bgo, bg_on, large, hook, slots):
        if hook is not None:
            hook(1, large)
        oam = self.oam
        palette = self.palette
        read = self.mapper.ppu_read
        h = 16 if large else 8
        sp_pt = 0x1000 if (self.ctrl & 0x08) else 0
        clip = 0 if (self.mask & 0x04) else 8
        drawn = bytearray(256)
        hit = -1
        for i in slots:
            dy = y - oam[i] - 1
            tile = oam[i + 1]
            attr = oam[i + 2]
            sx = oam[i + 3]
            if attr & 0x80:
                dy = h - 1 - dy
            if large:
                a = (((tile & 1) << 12) | ((tile & 0xFE) << 4)
                     | ((dy & 8) << 1) | (dy & 7))
            else:
                a = sp_pt | (tile << 4) | dy
            lo = read(a)
            hi = read(a | 8)
            if not (lo | hi):
                continue
            pattern = _decode_pattern_row(lo, hi)
            if attr & 0x40:
                pattern = pattern[::-1]
            pal = 0x10 | ((attr & 3) << 2)
            behind = attr & 0x20
            xx = sx - 1
            for p in pattern:
                xx += 1
                if not p:
                    continue
                if xx > 255:
                    break
                if xx < clip or drawn[xx]:
                    continue
                drawn[xx] = 1
                bgpix = bgo[xx]
                if i == 0 and bgpix and hit < 0 and bg_on and xx != 255:
                    hit = xx
                if behind and bgpix:
                    continue
                out[xx] = palette[pal | p] & 0x3F
        if hit >= 0 and not (self.status & 0x40) and self.hit_cycle < 0:
            self.hit_cycle = start + (hit + 2) / self.timing.ppu_per_cpu

    def _eval_overflow(self, line):
        if self._ovf_dirty:
            h = 16 if (self.ctrl & 0x20) else 8
            counts = bytearray(256)
            for yy in self.oam[0::4]:
                for k in range(yy, min(yy + h, 256)):
                    counts[k] += 1
            self._ovf_counts = counts
            self._ovf_dirty = False
        if self._ovf_counts[line] > 8:
            self.status |= 0x20

    # -- scanline timing -----------------------------------------------------------
    @property
    def prerender_line(self):
        return self.timing.scanlines - 1

    def begin_line(self, line, start):
        """Dot 0..1 of `line`; `start` is the CPU cycle the line begins on."""
        self.scanline = line
        pre = self.prerender_line
        self.mapper.line_start(line, bool(self.mask & 0x18))
        if line < 240:
            if self.mask & 0x18:
                if not (self.status & 0x20):
                    self._eval_overflow(line)
                self._render_line(line, start)
            else:
                base = line << 8
                self.framebuffer[base:base + 256] = \
                    bytes((self.palette[0] & 0x3F,)) * 256
        elif line == self.timing.vblank_line:
            # -2 means a $2002 read already saw (and acked) the rise, which
            # also suppresses NMI for this frame on real 2C02 hardware.
            if self._vbl_at != -2.0:
                self.status |= 0x80
            self._vbl_at = -1.0
            if (self.ctrl & 0x80) and (self.status & 0x80) and self.cpu is not None:
                self.cpu.pending_nmi = True
        elif line == pre:
            self.status &= 0x1F
            self.hit_cycle = -1.0
            self._vbl_clr_at = -1.0

    def end_line(self, line):
        """Dots 256-260: y increment, horizontal (and pre-render vertical) copy."""
        rendering = self.mask & 0x18
        pre = self.prerender_line
        if rendering:
            if line < 240:
                v = self.v
                if (v & 0x7000) != 0x7000:
                    v += 0x1000
                else:
                    v &= 0x0FFF
                    cy = (v >> 5) & 0x1F
                    if cy == 29:
                        cy = 0
                        v ^= 0x0800
                    elif cy == 31:
                        cy = 0
                    else:
                        cy += 1
                    v = (v & 0x7C1F) | (cy << 5)
                self.v = (v & 0x7BE0) | (self.t & 0x041F)
            elif line == pre:
                self.v = self.t
        # Mapper counters are written against NTSC numbering (0-239 visible,
        # 261 pre-render); PAL/Dendy idle lines map to 240.
        self.mapper.on_scanline(
            line if line < 240 else (261 if line == pre else 240),
            bool(rendering))
        if line == pre:
            self.frame += 1
            self.odd_frame = not self.odd_frame
            if self.apu is not None:
                self.apu.on_ppu_frame(self.frame)


# --- APU (2A03 audio synthesis) ---

_LENGTH_TABLE = (
    10, 254, 20, 2, 40, 4, 80, 6, 160, 8, 60, 10, 14, 12, 26, 14,
    12, 16, 24, 18, 48, 20, 96, 22, 192, 24, 72, 26, 16, 28, 32, 30,
)

_NOISE_PERIOD_NTSC = (
    4, 8, 16, 32, 64, 96, 128, 160,
    202, 254, 380, 508, 762, 1016, 2034, 4068,
)

_NOISE_PERIOD_PAL = (
    4, 8, 14, 30, 60, 88, 118, 148,
    188, 236, 354, 472, 708, 944, 1890, 3778,
)

_DMC_RATE_NTSC = (
    428, 380, 340, 320, 286, 254, 226, 214, 190, 160, 142, 128, 106, 84, 72, 54,
)

_DMC_RATE_PAL = (
    398, 354, 316, 298, 276, 236, 210, 198, 176, 148, 132, 118, 98, 78, 66, 50,
)

_DUTY_SEQ = (
    (0, 1, 0, 0, 0, 0, 0, 0),
    (0, 1, 1, 0, 0, 0, 0, 0),
    (0, 1, 1, 1, 1, 0, 0, 0),
    (1, 0, 0, 1, 1, 1, 1, 1),
)

# CPU-cycle positions of the 2A03 frame sequencer.  Channel behavior and the
# lookup tables here were cross-checked against FCEUX's src/sound.cpp; this is
# a clean Python implementation rather than embedded FCEUX/C++ code.
_FRAME_STEPS_4 = (
    (7457, True, False),
    (14913, True, True),
    (22371, True, False),
    (29829, True, True),
)
_FRAME_STEPS_5 = (
    (7457, True, False),
    (14913, True, True),
    (22371, True, False),
    (29829, False, False),
    (37281, True, True),
)
_FRAME_STEPS_4_PAL = (
    (8313, True, False),
    (16627, True, True),
    (24939, True, False),
    (33253, True, True),
)
_FRAME_STEPS_5_PAL = (
    (8313, True, False),
    (16627, True, True),
    (24939, True, False),
    (33253, False, False),
    (41565, True, True),
)


class _Pulse:
    __slots__ = (
        "enabled", "channel", "timer", "timer_period", "duty", "duty_step",
        "length_counter", "length_halt", "volume", "constant_volume",
        "envelope_loop", "envelope_start", "envelope_divider", "envelope_counter",
        "sweep_enabled", "sweep_period", "sweep_negate", "sweep_shift",
        "sweep_reload", "sweep_divider", "sweep_counter", "target_period",
    )

    def __init__(self, channel):
        self.channel = channel
        self.reset()

    def reset(self):
        self.enabled = False
        self.timer = 0
        self.timer_period = 0
        self.duty = 0
        self.duty_step = 0
        self.length_counter = 0
        self.length_halt = False
        self.volume = 0
        self.constant_volume = False
        self.envelope_loop = False
        self.envelope_start = False
        self.envelope_divider = 0
        self.envelope_counter = 0
        self.sweep_enabled = False
        self.sweep_period = 0
        self.sweep_negate = False
        self.sweep_shift = 0
        self.sweep_reload = False
        self.sweep_divider = 0
        self.sweep_counter = 0
        self.target_period = 0

    def write_reg0(self, val):
        self.duty = (val >> 6) & 3
        self.length_halt = bool(val & 0x20)
        self.envelope_loop = bool(val & 0x20)
        self.constant_volume = bool(val & 0x10)
        self.volume = val & 0x0F

    def write_reg1(self, val):
        self.sweep_enabled = bool(val & 0x80)
        self.sweep_period = (val >> 4) & 7
        self.sweep_negate = bool(val & 0x08)
        self.sweep_shift = val & 7
        self.sweep_reload = True
        self._update_target()

    def write_reg2(self, val):
        self.timer_period = (self.timer_period & 0x700) | val
        self._update_target()

    def write_reg3(self, val):
        self.timer_period = (self.timer_period & 0xFF) | ((val & 7) << 8)
        if self.enabled:
            self.length_counter = _LENGTH_TABLE[(val >> 3) & 0x1F]
        self.duty_step = 0
        self.envelope_start = True
        self._update_target()

    def _update_target(self):
        change = self.timer_period >> self.sweep_shift
        if self.sweep_negate:
            if self.channel == 0:
                change = -change - 1
            else:
                change = -change
        self.target_period = self.timer_period + change

    def clock_timer(self, cycles=1):
        period = (self.timer_period + 1) * 2
        if cycles <= self.timer:
            self.timer -= cycles
            return
        remaining = cycles - self.timer - 1
        steps = 1 + remaining // period
        self.timer = period - 1 - (remaining % period)
        self.duty_step = (self.duty_step + steps) & 7

    def clock_envelope(self):
        if self.envelope_start:
            self.envelope_start = False
            self.envelope_counter = 15
            self.envelope_divider = self.volume
        elif self.envelope_divider:
            self.envelope_divider -= 1
        else:
            self.envelope_divider = self.volume
            if self.envelope_counter:
                self.envelope_counter -= 1
            elif self.envelope_loop:
                self.envelope_counter = 15

    def clock_length(self):
        if not self.length_halt and self.length_counter:
            self.length_counter -= 1

    def clock_sweep(self):
        if self.sweep_divider == 0:
            if self.sweep_enabled and self.sweep_shift and self.timer_period >= 8:
                if 0 < self.target_period <= 0x7FF:
                    self.timer_period = self.target_period
                    self._update_target()
        if self.sweep_divider == 0 or self.sweep_reload:
            self.sweep_divider = self.sweep_period
            self.sweep_reload = False
        else:
            self.sweep_divider -= 1

    def level(self):
        """Volume while the duty sequencer is high; 0 when muted.  The sweep
        unit mutes on overflow even while sweeping is switched off."""
        if not self.enabled or not self.length_counter or self.timer_period < 8:
            return 0
        if self.target_period > 0x7FF:
            return 0
        return self.volume if self.constant_volume else self.envelope_counter

    def output(self):
        if not self.enabled or not self.length_counter or self.timer_period < 8:
            return 0
        if self.target_period > 0x7FF:
            return 0
        seq = _DUTY_SEQ[self.duty][self.duty_step]
        if not seq:
            return 0
        if self.constant_volume:
            return self.volume
        return self.envelope_counter


class _Triangle:
    __slots__ = (
        "enabled", "timer", "timer_period", "length_counter", "length_halt",
        "linear_counter", "linear_reload_value", "linear_reload_flag",
        "control_flag", "step",
    )

    def __init__(self):
        self.reset()

    def reset(self):
        self.enabled = False
        self.timer = 0
        self.timer_period = 0
        self.length_counter = 0
        self.length_halt = False
        self.linear_counter = 0
        self.linear_reload_value = 0
        self.linear_reload_flag = False
        self.control_flag = False
        self.step = 0

    def write_reg0(self, val):
        self.control_flag = bool(val & 0x80)
        self.length_halt = self.control_flag
        self.linear_reload_value = val & 0x7F

    def write_reg2(self, val):
        self.timer_period = (self.timer_period & 0x700) | val

    def write_reg3(self, val):
        self.timer_period = (self.timer_period & 0xFF) | ((val & 7) << 8)
        if self.enabled:
            self.length_counter = _LENGTH_TABLE[(val >> 3) & 0x1F]
        self.linear_reload_flag = True

    def clock_timer(self, cycles=1):
        period = self.timer_period + 1
        if cycles <= self.timer:
            self.timer -= cycles
            return
        remaining = cycles - self.timer - 1
        steps = 1 + remaining // period
        self.timer = period - 1 - (remaining % period)
        if self.timer_period >= 2 and self.linear_counter and self.length_counter:
            self.step = (self.step + steps) & 31

    def clock_linear(self):
        if self.linear_reload_flag:
            self.linear_counter = self.linear_reload_value
        elif self.linear_counter:
            self.linear_counter -= 1
        if not self.control_flag:
            self.linear_reload_flag = False

    def clock_length(self):
        if not self.length_halt and self.length_counter:
            self.length_counter -= 1

    def output(self):
        if not self.enabled or not self.length_counter or not self.linear_counter:
            return 0
        if self.timer_period < 2:
            return 7
        step = self.step
        if step < 16:
            return step
        return 31 - step


class _Noise:
    __slots__ = (
        "enabled", "timer", "timer_period", "mode", "shift", "length_counter",
        "length_halt", "volume", "constant_volume", "envelope_loop",
        "envelope_start", "envelope_divider", "envelope_counter",
        "period_index",
    )

    def __init__(self):
        self.reset()

    def reset(self):
        self.enabled = False
        self.timer = 0
        self.timer_period = _NOISE_PERIOD_NTSC[0]
        self.period_index = 0
        self.mode = 0
        self.shift = 1
        self.length_counter = 0
        self.length_halt = False
        self.volume = 0
        self.constant_volume = False
        self.envelope_loop = False
        self.envelope_start = False
        self.envelope_divider = 0
        self.envelope_counter = 0

    def write_reg0(self, val):
        self.length_halt = bool(val & 0x20)
        self.envelope_loop = bool(val & 0x20)
        self.constant_volume = bool(val & 0x10)
        self.volume = val & 0x0F

    def write_reg2(self, val):
        self.mode = (val >> 7) & 1
        self.period_index = val & 0x0F
        self.timer_period = _NOISE_PERIOD_NTSC[self.period_index]

    def write_reg2_pal(self, val):
        self.mode = (val >> 7) & 1
        self.period_index = val & 0x0F
        self.timer_period = _NOISE_PERIOD_PAL[self.period_index]

    def write_reg3(self, val):
        if self.enabled:
            self.length_counter = _LENGTH_TABLE[(val >> 3) & 0x1F]
        self.envelope_start = True

    def clock_timer(self, cycles=1):
        period = max(1, self.timer_period)
        if cycles <= self.timer:
            self.timer -= cycles
            return
        remaining = cycles - self.timer - 1
        steps = 1 + remaining // period
        self.timer = period - 1 - (remaining % period)
        tap = 6 if self.mode else 1
        for _ in range(steps):
            feedback = (self.shift & 1) ^ ((self.shift >> tap) & 1)
            self.shift = (self.shift >> 1) | (feedback << 14)

    def clock_envelope(self):
        if self.envelope_start:
            self.envelope_start = False
            self.envelope_counter = 15
            self.envelope_divider = self.volume
        elif self.envelope_divider:
            self.envelope_divider -= 1
        else:
            self.envelope_divider = self.volume
            if self.envelope_counter:
                self.envelope_counter -= 1
            elif self.envelope_loop:
                self.envelope_counter = 15

    def clock_length(self):
        if not self.length_halt and self.length_counter:
            self.length_counter -= 1

    def level(self):
        if not self.enabled or not self.length_counter:
            return 0
        return self.volume if self.constant_volume else self.envelope_counter

    def output(self):
        if not self.enabled or not self.length_counter or (self.shift & 1):
            return 0
        if self.constant_volume:
            return self.volume
        return self.envelope_counter


class _DMC:
    __slots__ = (
        "enabled", "irq_enabled", "loop", "rate_index", "timer", "rate_period",
        "output_level", "sample_addr", "sample_length", "current_addr",
        "bytes_remaining", "shift", "bits_remaining", "silence", "irq_pending",
        "sample_buffer", "sample_buffer_empty", "bus", "rates",
    )

    def __init__(self):
        self.bus = None
        self.rates = _DMC_RATE_NTSC
        self.reset()

    def reset(self):
        self.enabled = False
        self.irq_enabled = False
        self.loop = False
        self.rate_index = 0
        self.timer = 0
        self.rate_period = self.rates[0]
        self.output_level = 0
        self.sample_addr = 0
        self.sample_length = 0
        self.current_addr = 0
        self.bytes_remaining = 0
        self.shift = 0
        self.bits_remaining = 0
        self.silence = True
        self.irq_pending = False
        self.sample_buffer = 0
        self.sample_buffer_empty = True

    def write_reg0(self, val):
        self.irq_enabled = bool(val & 0x80)
        self.loop = bool(val & 0x40)
        self.rate_index = val & 0x0F
        self.rate_period = self.rates[self.rate_index]
        if not self.irq_enabled:
            self.irq_pending = False

    def write_reg1(self, val):
        self.output_level = val & 0x7F

    def write_reg2(self, val):
        self.sample_addr = 0xC000 | (val << 6)

    def write_reg3(self, val):
        self.sample_length = (val << 4) | 1

    def start(self):
        if not self.bytes_remaining:
            self.current_addr = self.sample_addr
            self.bytes_remaining = self.sample_length
        self._fill_sample_buffer()

    def clock_timer(self, cycles=1):
        if self.sample_buffer_empty and self.bytes_remaining:
            self._fill_sample_buffer()
        period = max(1, self.rate_period)
        if cycles <= self.timer:
            self.timer -= cycles
            return
        remaining = cycles - self.timer - 1
        steps = 1 + remaining // period
        self.timer = period - 1 - (remaining % period)
        for _ in range(steps):
            if not self.silence:
                if self.shift & 1:
                    if self.output_level <= 125:
                        self.output_level += 2
                elif self.output_level >= 2:
                    self.output_level -= 2
            self.shift >>= 1
            if self.bits_remaining:
                self.bits_remaining -= 1
            if not self.bits_remaining:
                self.bits_remaining = 8
                if self.sample_buffer_empty:
                    self.silence = True
                else:
                    self.silence = False
                    self.shift = self.sample_buffer
                    self.sample_buffer_empty = True
                self._fill_sample_buffer()

    def _fill_sample_buffer(self):
        if not self.enabled or not self.sample_buffer_empty:
            return
        if not self.bytes_remaining:
            return
        if self.bus is not None:
            self.sample_buffer = self.bus.read(self.current_addr)
            if hasattr(self.bus, "dma_stall"):
                self.bus.dma_stall += 4
        else:
            self.sample_buffer = 0
        self.sample_buffer_empty = False
        self.current_addr = 0x8000 if self.current_addr == 0xFFFF else self.current_addr + 1
        self.bytes_remaining -= 1
        if not self.bytes_remaining:
            if self.loop:
                self.current_addr = self.sample_addr
                self.bytes_remaining = self.sample_length
            else:
                if self.irq_enabled:
                    self.irq_pending = True

    def output(self):
        # $4011 is a direct DAC load, so its level remains in the mixer even
        # when the DMC sample reader is disabled through $4015.
        return self.output_level


_PULSE_MIX = tuple(95.52 / (8128.0 / n + 100.0) if n else 0.0
                   for n in range(31))
_TRI_MIX = tuple((n if n < 16 else 31 - n) / 8227.0 for n in range(32))


def _mix_channels(p1, p2, tri, noise, dmc):
    pulse = p1 + p2
    if pulse:
        pulse_out = 95.52 / (8128.0 / pulse + 100.0)
    else:
        pulse_out = 0.0
    tnd_input = tri / 8227.0 + noise / 12241.0 + dmc / 22638.0
    if tnd_input:
        tnd_out = 159.79 / (1.0 / tnd_input + 100.0)
    else:
        tnd_out = 0.0
    return pulse_out + tnd_out


class APU:
    def __init__(self, timing=NTSC_TIMING):
        self.bus = None
        self.cpu = None
        self.audio = None
        self.exp_audio = None
        self.timing = timing
        self.reg = bytearray(0x18)
        self.pulse1 = _Pulse(0)
        self.pulse2 = _Pulse(1)
        self.triangle = _Triangle()
        self.noise = _Noise()
        self.dmc = _DMC()
        self.frame_mode = 0
        self.frame_irq_inhibit = False
        self.frame_irq_pending = False
        self.frame_step = 0
        self.frame_counter = 0
        self.frame_reset_delay = 0
        self.cpu_cycles = 0
        self.now = 0
        self.sample_accum = 0.0
        self.cycles_per_sample = timing.cpu_hz / SAMPLE_RATE
        self._sample_count = 0
        self._filter_in = 0.0
        self._filter_high = 0.0
        self._filter_low = 0.0
        self._high_pass_r = math.exp(-2.0 * math.pi * 90.0 / SAMPLE_RATE)
        self._low_pass_a = 1.0 - math.exp(-2.0 * math.pi * 14000.0 / SAMPLE_RATE)
        self._reset_channels()

    def set_timing(self, timing):
        self.timing = timing
        self.cycles_per_sample = timing.cpu_hz / SAMPLE_RATE
        if not timing.apu_pal:
            self.dmc.rates = _DMC_RATE_NTSC
            self.noise.timer_period = _NOISE_PERIOD_NTSC[self.noise.period_index]
        else:
            self.dmc.rates = _DMC_RATE_PAL
            self.noise.timer_period = _NOISE_PERIOD_PAL[self.noise.period_index]
        self.dmc.rate_period = self.dmc.rates[self.dmc.rate_index]

    def _reset_channels(self):
        self.pulse1.reset()
        self.pulse2.reset()
        self.triangle.reset()
        self.noise.reset()
        self.dmc.reset()
        self.dmc.bus = self.bus

    def write(self, addr, val):
        self._flush_pending()
        val &= 0xFF
        if addr == 0x4017:
            self.frame_irq_inhibit = bool(val & 0x40)
            self.frame_mode = bool(val & 0x80)
            if self.frame_irq_inhibit:
                self.frame_irq_pending = False
            # The hardware applies a $4017 reset three or four CPU cycles
            # later depending on phase.  Keeping the delay prevents envelope
            # clicks in games that rewrite the frame counter mid-note.
            self.frame_reset_delay = 3 if (self.now & 1) else 4
            return
        addr -= 0x4000
        if 0 <= addr < len(self.reg):
            self.reg[addr] = val
        if addr == 0x15:
            self.pulse1.enabled = bool(val & 0x01)
            self.pulse2.enabled = bool(val & 0x02)
            self.triangle.enabled = bool(val & 0x04)
            self.noise.enabled = bool(val & 0x08)
            self.dmc.enabled = bool(val & 0x10)
            if not self.pulse1.enabled:
                self.pulse1.length_counter = 0
            if not self.pulse2.enabled:
                self.pulse2.length_counter = 0
            if not self.triangle.enabled:
                self.triangle.length_counter = 0
            if not self.noise.enabled:
                self.noise.length_counter = 0
            self.dmc.irq_pending = False
            if val & 0x10:
                self.dmc.start()
            else:
                self.dmc.bytes_remaining = 0
            return
        if addr <= 0x03:
            (self.pulse1.write_reg0, self.pulse1.write_reg1,
             self.pulse1.write_reg2, self.pulse1.write_reg3)[addr](val)
        elif addr <= 0x07:
            off = addr - 4
            (self.pulse2.write_reg0, self.pulse2.write_reg1,
             self.pulse2.write_reg2, self.pulse2.write_reg3)[off](val)
        elif addr <= 0x0B:
            off = addr - 8
            if off == 0:
                self.triangle.write_reg0(val)
            elif off == 2:
                self.triangle.write_reg2(val)
            elif off == 3:
                self.triangle.write_reg3(val)
        elif addr <= 0x0F:
            off = addr - 0x0C
            if off == 0:
                self.noise.write_reg0(val)
            elif off == 2:
                if not self.timing.apu_pal:
                    self.noise.write_reg2(val)
                else:
                    self.noise.write_reg2_pal(val)
            elif off == 3:
                self.noise.write_reg3(val)
        elif addr <= 0x13:
            off = addr - 0x10
            (self.dmc.write_reg0, self.dmc.write_reg1,
             self.dmc.write_reg2, self.dmc.write_reg3)[off](val)

    def read_status(self):
        self._flush_pending()
        status = 0
        if self.pulse1.length_counter:
            status |= 0x01
        if self.pulse2.length_counter:
            status |= 0x02
        if self.triangle.length_counter:
            status |= 0x04
        if self.noise.length_counter:
            status |= 0x08
        if self.dmc.bytes_remaining:
            status |= 0x10
        if self.frame_irq_pending:
            status |= 0x40
        if self.dmc.irq_pending:
            status |= 0x80
        self.frame_irq_pending = False      # the DMC flag survives a read
        return status

    def _quarter_frame(self):
        self.pulse1.clock_envelope()
        self.pulse2.clock_envelope()
        self.triangle.clock_linear()
        self.noise.clock_envelope()

    def _half_frame(self):
        self.pulse1.clock_length()
        self.pulse2.clock_length()
        self.triangle.clock_length()
        self.noise.clock_length()
        self.pulse1.clock_sweep()
        self.pulse2.clock_sweep()

    def _frame_steps(self):
        if not self.timing.apu_pal:
            return _FRAME_STEPS_5 if self.frame_mode else _FRAME_STEPS_4
        return _FRAME_STEPS_5_PAL if self.frame_mode else _FRAME_STEPS_4_PAL

    def _frame_sequencer(self):
        steps = self._frame_steps()
        while self.frame_step < len(steps):
            cycle, quarter, half = steps[self.frame_step]
            if self.frame_counter < cycle:
                break
            if quarter:
                self._quarter_frame()
            if half:
                self._half_frame()
            if (not self.frame_mode and self.frame_step == 3
                    and not self.frame_irq_inhibit):
                self.frame_irq_pending = True
            self.frame_step += 1
            if self.frame_step >= len(steps):
                self.frame_counter = max(0, self.frame_counter - cycle - 1)
                self.frame_step = 0
                break

    # -- clocking ------------------------------------------------------------
    # The APU runs lazily: it remembers the CPU cycle it has reached and is
    # brought up to date on register traffic, at every half scanline and
    # whenever next_event() says that an IRQ or a DMC fetch is due.
    _ACCESS = 3         # register access lands on the last cycle of STA/LDA abs

    def _flush_pending(self):
        if self.cpu is not None:
            self.run_to(self.cpu.cycles + self._ACCESS)

    def clock(self, cycles=1):
        """Per-instruction hook for CPU.step(); cycles are already counted."""
        now = self.cpu.cycles if self.cpu is not None else self.now + cycles
        if now >= self.next_event() or now - self.now >= 32:
            self.run_to(now)

    def next_event(self):
        """CPU cycle of the next frame IRQ or DMC sample fetch."""
        due = self.now + 100000
        if not self.frame_mode and not self.frame_irq_inhibit \
                and not self.frame_irq_pending:
            due = (self.now + self.frame_reset_delay + 1
                   + self._frame_steps()[3][0]
                   - (0 if self.frame_reset_delay else self.frame_counter))
        d = self.dmc
        if d.bytes_remaining and d.enabled:
            left = 1
            if not d.sample_buffer_empty:
                left += d.timer + max(0, d.bits_remaining - 1) * d.rate_period
            due = min(due, self.now + left)
        return due

    def run_to(self, target):
        """Advance every channel to CPU cycle `target`, emitting samples."""
        left = target - self.now
        if left <= 0:
            return
        self.now = target
        self.cpu_cycles += left
        steps = self._frame_steps()
        while left > 0:
            if self.frame_reset_delay:
                n = min(left, self.frame_reset_delay)
                self._run_channels(n)
                left -= n
                self.frame_reset_delay -= n
                self.frame_counter += n
                if not self.frame_reset_delay:
                    self.frame_counter = 0
                    self.frame_step = 0
                    steps = self._frame_steps()
                    if self.frame_mode:
                        self._quarter_frame()
                        self._half_frame()
                continue
            n = min(left, max(1, steps[self.frame_step][0] - self.frame_counter))
            self._run_channels(n)
            left -= n
            self.frame_counter += n
            if self.frame_counter >= steps[self.frame_step][0]:
                self._frame_sequencer()

    def _run_channels(self, cycles):
        dmc = self.dmc
        # The DMC output unit never stops, but a silent one only needs phase.
        if dmc.silence and dmc.sample_buffer_empty and not dmc.bytes_remaining:
            t = dmc.timer - cycles
            if t < 0:
                n = 1 + (-t - 1) // dmc.rate_period
                dmc.timer = t + n * dmc.rate_period
                dmc.bits_remaining = (dmc.bits_remaining - n - 1) % 8 + 1
            else:
                dmc.timer = t
            dmc_busy = False
        else:
            dmc_busy = True
        audio = self.audio
        if audio is None or not AUDIO_ENABLED or AUDIO_FILES:
            if dmc_busy:
                dmc.clock_timer(cycles)
            self.sample_accum = 0.0
            return

        p1, p2, tri, noi = self.pulse1, self.pulse2, self.triangle, self.noise
        exp = self.exp_audio
        v1 = p1.level()
        v2 = p2.level()
        seq1 = _DUTY_SEQ[p1.duty]
        seq2 = _DUTY_SEQ[p2.duty]
        t1, d1, r1 = p1.timer, p1.duty_step, (p1.timer_period + 1) * 2
        t2, d2, r2 = p2.timer, p2.duty_step, (p2.timer_period + 1) * 2
        tt, ts, tr = tri.timer, tri.step, tri.timer_period + 1
        tri_on = (tri.enabled and tri.length_counter and tri.linear_counter
                  and tri.timer_period >= 2)
        vn = noi.level()
        nt, sh, nr = noi.timer, noi.shift, max(1, noi.timer_period)
        tap = 6 if noi.mode else 1
        dl = dmc.output_level / 22638.0
        acc = self.sample_accum
        per = self.cycles_per_sample
        f_in, f_high, f_low = self._filter_in, self._filter_high, self._filter_low
        hp, lp = self._high_pass_r, self._low_pass_a
        out = []
        left = cycles
        while left:
            n = int(per - acc) + 1
            if n > left:
                n = left
            left -= n
            acc += n
            if v1:
                t1 -= n
                while t1 < 0:
                    t1 += r1
                    d1 = (d1 + 1) & 7
            if v2:
                t2 -= n
                while t2 < 0:
                    t2 += r2
                    d2 = (d2 + 1) & 7
            if tri_on:
                tt -= n
                if tt < 0:
                    k = 1 + (-tt - 1) // tr
                    tt += k * tr
                    ts = (ts + k) & 31
            if vn:
                nt -= n
                while nt < 0:
                    nt += nr
                    sh = (sh >> 1) | (((sh ^ (sh >> tap)) & 1) << 14)
            if dmc_busy:
                dmc.clock_timer(n)
                dl = dmc.output_level / 22638.0
            if exp is not None:
                exp.audio_clock(n)
            if acc >= per:
                acc -= per
                mixed = _PULSE_MIX[(v1 if seq1[d1] else 0) + (v2 if seq2[d2] else 0)]
                x = _TRI_MIX[ts] + dl
                if vn and not sh & 1:
                    x += vn / 12241.0
                if x:
                    mixed += 159.79 / (1.0 / x + 100.0)
                if exp is not None:
                    mixed += exp.audio_output()
                # FCEUX also filters the raw nonlinear APU mix.  A lightweight
                # high-pass/low-pass pair removes the DAC's DC offset and
                # ultrasonic stair-stepping before the native PCM backend.
                f_high = mixed - f_in + hp * f_high
                f_in = mixed
                f_low += lp * (f_high - f_low)
                out.append(f_low)
        p1.timer, p1.duty_step = t1, d1
        p2.timer, p2.duty_step = t2, d2
        tri.timer, tri.step = tt, ts
        noi.timer, noi.shift = nt, sh
        self.sample_accum = acc
        self._filter_in, self._filter_high, self._filter_low = f_in, f_high, f_low
        if out:
            self._sample_count += len(out)
            audio.push_many(out)

    def on_ppu_frame(self, ppu_frame):
        """PPU hook retained for mapper/debug compatibility; audio is CPU-clocked."""

    def irq_pending(self):
        self._flush_pending()
        return self.frame_irq_pending or self.dmc.irq_pending

    def reset(self):
        """Reset button: $4015 is cleared (channels silenced, DMC IRQ acked)
        and the frame counter restarts as if $4017 had been rewritten."""
        self.write(0x4015, 0)
        self.write(0x4017, (0x80 if self.frame_mode else 0)
                   | (0x40 if self.frame_irq_inhibit else 0))
        self.frame_irq_pending = False


class AudioStream:
    """Low-latency mono PCM using only native OS APIs and ctypes."""

    _CHUNK = 512
    _POOL = 6
    _MIN_START = 768
    _MAX_LATENCY = SAMPLE_RATE // 5
    WHDR_DONE = 0x00000001
    WHDR_PREPARED = 0x00000002
    AUDIO_GAIN = 2.0

    def __init__(self, rate=SAMPLE_RATE):
        self.rate = rate
        self._queue = deque(maxlen=rate // 2)
        self._lock = threading.Lock()
        self._alive = False
        self._running = False
        self._backend = "none"
        self._last = 0
        self._play_thread = None
        self._pulse = None
        self._oss = -1
        self._winmm = None
        self._hwo = None
        self._pool = []
        self._pool_free = set()
        self._coreaudio = None
        self._audio_queue = None
        self._coreaudio_callback = None
        self._core_buffers = []
        self._alsa = None
        self._alsa_pcm = None
        self._alsa_error_handler = None

    @property
    def active(self):
        return self._running and self._backend != "none"

    def status(self):
        if not AUDIO_ENABLED:
            return "audio off"
        if self.active:
            names = {"winmm": "WinMM", "coreaudio": "CoreAudio", "alsa": "ALSA",
                     "pulse": "PulseAudio", "oss": "OSS"}
            return f"audio on ({names.get(self._backend, self._backend)}, {self.rate} Hz)"
        return "audio unavailable"

    def start(self):
        if not AUDIO_ENABLED or self.active:
            return
        self._alive = True
        if sys.platform == "win32":
            self._open_winmm()
        elif sys.platform == "darwin":
            self._open_coreaudio()
        else:
            # Linux and the BSDs: first backend that opens a device wins.
            for opener in (self._open_alsa, self._open_pulse, self._open_oss):
                opener()
                if self._backend != "none":
                    break
        if self._backend == "none":
            self._alive = False
            return
        self._running = True
        if self._backend in ("winmm", "alsa", "pulse", "oss"):
            self._play_thread = threading.Thread(
                target=self._play_loop, name="luiginesemu-audio", daemon=True)
            self._play_thread.start()

    def push(self, sample):
        if not self.active:
            return
        self.push_many((sample,))

    def push_many(self, samples):
        if self.active:
            with self._lock:
                self._queue.extend(samples)

    def _take_pcm(self, frames):
        with self._lock:
            if len(self._queue) > self._MAX_LATENCY:
                trim_to = self._MIN_START + self._CHUNK
                for _ in range(len(self._queue) - trim_to):
                    self._queue.popleft()
            take = min(frames, len(self._queue))
            samples = [self._queue.popleft() for _ in range(take)]
        gain = self.AUDIO_GAIN * 32767.0
        pcm = array("h", [int(max(-32767.0, min(32767.0, v * gain)))
                          for v in samples])
        if take < frames:
            # Fade out instead of dropping to zero, which would click.
            last = pcm[-1] if take else self._last
            pcm.extend(int(last * max(0.0, 1.0 - i / 128.0))
                       for i in range(frames - take))
        self._last = pcm[-1]
        return pcm.tobytes()

    def stop(self):
        self._alive = False
        self._running = False
        if self._backend == "winmm" and self._winmm is not None and self._hwo:
            self._winmm.waveOutReset(self._hwo)
        elif self._backend == "alsa" and self._alsa is not None and self._alsa_pcm:
            self._alsa.snd_pcm_drop(self._alsa_pcm)
        elif self._backend == "coreaudio" and self._coreaudio is not None and self._audio_queue:
            self._coreaudio.AudioQueueStop(self._audio_queue, True)
        if (self._play_thread is not None
                and self._play_thread is not threading.current_thread()):
            self._play_thread.join(timeout=0.5)
        if self._backend == "winmm":
            self._close_winmm()
        elif self._backend == "coreaudio":
            self._close_coreaudio()
        elif self._backend == "alsa":
            self._close_alsa()
        elif self._backend == "pulse":
            self._pulse[0].pa_simple_free(self._pulse[1])
            self._pulse = None
        elif self._backend == "oss":
            os.close(self._oss)
            self._oss = -1
        with self._lock:
            self._queue.clear()
        self._backend = "none"

    # -- Windows: waveOut -------------------------------------------------

    def _open_winmm(self):
        try:
            winmm = ctypes.windll.winmm
        except (AttributeError, OSError):
            return

        class WAVEFORMATEX(ctypes.Structure):
            _fields_ = [
                ("wFormatTag", ctypes.c_uint16), ("nChannels", ctypes.c_uint16),
                ("nSamplesPerSec", ctypes.c_uint32),
                ("nAvgBytesPerSec", ctypes.c_uint32),
                ("nBlockAlign", ctypes.c_uint16), ("wBitsPerSample", ctypes.c_uint16),
                ("cbSize", ctypes.c_uint16),
            ]

        class WAVEHDR(ctypes.Structure):
            _fields_ = [
                ("lpData", ctypes.c_void_p), ("dwBufferLength", ctypes.c_uint32),
                ("dwBytesRecorded", ctypes.c_uint32), ("dwUser", ctypes.c_size_t),
                ("dwFlags", ctypes.c_uint32), ("dwLoops", ctypes.c_uint32),
                ("lpNext", ctypes.c_void_p), ("reserved", ctypes.c_size_t),
            ]

        winmm.waveOutOpen.argtypes = [ctypes.POINTER(ctypes.c_void_p), ctypes.c_uint,
                                      ctypes.POINTER(WAVEFORMATEX), ctypes.c_void_p,
                                      ctypes.c_void_p, ctypes.c_uint]
        winmm.waveOutPrepareHeader.argtypes = [
            ctypes.c_void_p, ctypes.POINTER(WAVEHDR), ctypes.c_uint]
        winmm.waveOutWrite.argtypes = [
            ctypes.c_void_p, ctypes.POINTER(WAVEHDR), ctypes.c_uint]
        winmm.waveOutUnprepareHeader.argtypes = [
            ctypes.c_void_p, ctypes.POINTER(WAVEHDR), ctypes.c_uint]
        winmm.waveOutReset.argtypes = [ctypes.c_void_p]
        winmm.waveOutClose.argtypes = [ctypes.c_void_p]
        fmt = WAVEFORMATEX(1, 1, self.rate, self.rate * 2, 2, 16, 0)
        handle = ctypes.c_void_p()
        if winmm.waveOutOpen(ctypes.byref(handle), 0xFFFFFFFF, ctypes.byref(fmt),
                             None, None, 0) != 0:
            return
        self._winmm = winmm
        self._hwo = handle
        self._pool = []
        self._pool_free = set(range(self._POOL))
        for _ in range(self._POOL):
            buf = ctypes.create_string_buffer(self._CHUNK * 2)
            hdr = WAVEHDR(ctypes.cast(buf, ctypes.c_void_p), self._CHUNK * 2,
                          0, 0, 0, 0, None, 0)
            self._pool.append((buf, hdr))
        self._backend = "winmm"

    def _release_winmm_buffer(self, idx):
        if idx in self._pool_free:
            return
        _, hdr = self._pool[idx]
        if hdr.dwFlags & self.WHDR_PREPARED:
            self._winmm.waveOutUnprepareHeader(
                self._hwo, ctypes.byref(hdr), ctypes.sizeof(hdr))
        hdr.dwFlags = 0
        self._pool_free.add(idx)

    def _reap_winmm(self):
        for idx, (_, hdr) in enumerate(self._pool):
            if idx not in self._pool_free and hdr.dwFlags & self.WHDR_DONE:
                self._release_winmm_buffer(idx)

    def _winmm_loop(self):
        while self._alive:
            self._reap_winmm()
            with self._lock:
                ready = len(self._queue) >= self._MIN_START
            if not ready or not self._pool_free:
                time.sleep(0.001)
                continue
            idx = min(self._pool_free)
            self._pool_free.remove(idx)
            buf, hdr = self._pool[idx]
            pcm = self._take_pcm(self._CHUNK)
            ctypes.memmove(buf, pcm, len(pcm))
            hdr.dwBufferLength = len(pcm)
            hdr.dwFlags = 0
            if self._winmm.waveOutPrepareHeader(
                    self._hwo, ctypes.byref(hdr), ctypes.sizeof(hdr)) != 0:
                self._pool_free.add(idx)
                continue
            if self._winmm.waveOutWrite(
                    self._hwo, ctypes.byref(hdr), ctypes.sizeof(hdr)) != 0:
                self._release_winmm_buffer(idx)

    def _close_winmm(self):
        if self._winmm is None or not self._hwo:
            return
        self._winmm.waveOutReset(self._hwo)
        for idx in range(len(self._pool)):
            self._release_winmm_buffer(idx)
        self._winmm.waveOutClose(self._hwo)
        self._hwo = None
        self._winmm = None
        self._pool.clear()

    # -- macOS: AudioQueue ------------------------------------------------

    def _open_coreaudio(self):
        try:
            audio = ctypes.CDLL(
                "/System/Library/Frameworks/AudioToolbox.framework/AudioToolbox")
        except OSError:
            return

        class AudioStreamBasicDescription(ctypes.Structure):
            _fields_ = [
                ("mSampleRate", ctypes.c_double), ("mFormatID", ctypes.c_uint32),
                ("mFormatFlags", ctypes.c_uint32), ("mBytesPerPacket", ctypes.c_uint32),
                ("mFramesPerPacket", ctypes.c_uint32), ("mBytesPerFrame", ctypes.c_uint32),
                ("mChannelsPerFrame", ctypes.c_uint32), ("mBitsPerChannel", ctypes.c_uint32),
                ("mReserved", ctypes.c_uint32),
            ]

        class AudioQueueBuffer(ctypes.Structure):
            _fields_ = [
                ("mAudioDataBytesCapacity", ctypes.c_uint32),
                ("mAudioData", ctypes.c_void_p),
                ("mAudioDataByteSize", ctypes.c_uint32),
                ("mUserData", ctypes.c_void_p),
                ("mPacketDescriptionCapacity", ctypes.c_uint32),
                ("mPacketDescriptions", ctypes.c_void_p),
            ]

        buffer_ref = ctypes.POINTER(AudioQueueBuffer)
        callback_type = ctypes.CFUNCTYPE(None, ctypes.c_void_p, ctypes.c_void_p, buffer_ref)
        audio.AudioQueueNewOutput.argtypes = [
            ctypes.POINTER(AudioStreamBasicDescription), callback_type,
            ctypes.c_void_p, ctypes.c_void_p, ctypes.c_void_p, ctypes.c_uint32,
            ctypes.POINTER(ctypes.c_void_p),
        ]
        audio.AudioQueueAllocateBuffer.argtypes = [
            ctypes.c_void_p, ctypes.c_uint32, ctypes.POINTER(buffer_ref)]
        audio.AudioQueueEnqueueBuffer.argtypes = [
            ctypes.c_void_p, buffer_ref, ctypes.c_uint32, ctypes.c_void_p]
        audio.AudioQueueStart.argtypes = [ctypes.c_void_p, ctypes.c_void_p]
        audio.AudioQueueStop.argtypes = [ctypes.c_void_p, ctypes.c_ubyte]
        audio.AudioQueueDispose.argtypes = [ctypes.c_void_p, ctypes.c_ubyte]

        def fill_buffer(_user, queue, buffer):
            if not self._alive:
                return
            pcm = self._take_pcm(self._CHUNK)
            ctypes.memmove(buffer.contents.mAudioData, pcm, len(pcm))
            buffer.contents.mAudioDataByteSize = len(pcm)
            audio.AudioQueueEnqueueBuffer(queue, buffer, 0, None)

        callback = callback_type(fill_buffer)
        # 'lpcm', signed integer, packed, native-endian mono 16-bit.
        fmt = AudioStreamBasicDescription(
            float(self.rate), 0x6C70636D, 0x0C, 2, 1, 2, 1, 16, 0)
        queue = ctypes.c_void_p()
        if audio.AudioQueueNewOutput(
                ctypes.byref(fmt), callback, None, None, None, 0,
                ctypes.byref(queue)) != 0:
            return
        self._coreaudio = audio
        self._audio_queue = queue
        self._coreaudio_callback = callback
        self._core_buffers = []
        for _ in range(self._POOL):
            buffer = buffer_ref()
            if audio.AudioQueueAllocateBuffer(
                    queue, self._CHUNK * 2, ctypes.byref(buffer)) != 0:
                self._close_coreaudio()
                return
            self._core_buffers.append(buffer)
            fill_buffer(None, queue, buffer)
        if audio.AudioQueueStart(queue, None) != 0:
            self._close_coreaudio()
            return
        self._backend = "coreaudio"

    def _close_coreaudio(self):
        if self._coreaudio is not None and self._audio_queue:
            self._coreaudio.AudioQueueStop(self._audio_queue, True)
            self._coreaudio.AudioQueueDispose(self._audio_queue, True)
        self._audio_queue = None
        self._coreaudio = None
        self._coreaudio_callback = None
        self._core_buffers.clear()

    # -- Linux: ALSA ------------------------------------------------------

    def _open_alsa(self):
        name = ctypes.util.find_library("asound") or "libasound.so.2"
        try:
            alsa = ctypes.CDLL(name)
        except OSError:
            return
        error_type = ctypes.CFUNCTYPE(
            None, ctypes.c_char_p, ctypes.c_int, ctypes.c_char_p,
            ctypes.c_int, ctypes.c_char_p)
        self._alsa_error_handler = error_type(lambda *_args: None)
        try:
            alsa.snd_lib_error_set_handler(self._alsa_error_handler)
        except AttributeError:
            pass
        alsa.snd_pcm_open.argtypes = [ctypes.POINTER(ctypes.c_void_p), ctypes.c_char_p,
                                      ctypes.c_int, ctypes.c_int]
        alsa.snd_pcm_set_params.argtypes = [ctypes.c_void_p, ctypes.c_int,
                                            ctypes.c_int, ctypes.c_uint,
                                            ctypes.c_uint, ctypes.c_int,
                                            ctypes.c_uint]
        alsa.snd_pcm_writei.argtypes = [ctypes.c_void_p, ctypes.c_void_p, ctypes.c_ulong]
        alsa.snd_pcm_writei.restype = ctypes.c_long
        alsa.snd_pcm_recover.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.c_int]
        alsa.snd_pcm_drop.argtypes = [ctypes.c_void_p]
        alsa.snd_pcm_close.argtypes = [ctypes.c_void_p]
        pcm = ctypes.c_void_p()
        if alsa.snd_pcm_open(ctypes.byref(pcm), b"default", 0, 0) < 0:
            return
        # S16_LE=2, RW_INTERLEAVED=3, mono, 80 ms hardware latency.
        if alsa.snd_pcm_set_params(pcm, 2, 3, 1, self.rate, 1, 80000) < 0:
            alsa.snd_pcm_close(pcm)
            return
        self._alsa = alsa
        self._alsa_pcm = pcm
        self._backend = "alsa"

    def _alsa_loop(self):
        while self._alive:
            with self._lock:
                ready = len(self._queue) >= self._MIN_START
            if not ready:
                time.sleep(0.001)
                continue
            pcm = self._take_pcm(self._CHUNK)
            data = ctypes.create_string_buffer(pcm)
            result = self._alsa.snd_pcm_writei(
                self._alsa_pcm, ctypes.cast(data, ctypes.c_void_p), self._CHUNK)
            if result < 0:
                self._alsa.snd_pcm_recover(self._alsa_pcm, int(result), 1)

    def _close_alsa(self):
        if self._alsa is not None and self._alsa_pcm:
            self._alsa.snd_pcm_drop(self._alsa_pcm)
            self._alsa.snd_pcm_close(self._alsa_pcm)
        self._alsa_pcm = None
        self._alsa = None
        self._alsa_error_handler = None

    # -- Linux without the ALSA bridge: PulseAudio / PipeWire ---------------

    def _open_pulse(self):
        try:
            pa = ctypes.CDLL(ctypes.util.find_library("pulse-simple")
                             or "libpulse-simple.so.0")
        except OSError:
            return

        class SampleSpec(ctypes.Structure):
            _fields_ = [("format", ctypes.c_int), ("rate", ctypes.c_uint32),
                        ("channels", ctypes.c_uint8)]

        class BufferAttr(ctypes.Structure):
            _fields_ = [(n, ctypes.c_uint32) for n in
                        ("maxlength", "tlength", "prebuf", "minreq", "fragsize")]

        pa.pa_simple_new.restype = ctypes.c_void_p
        pa.pa_simple_new.argtypes = [
            ctypes.c_char_p, ctypes.c_char_p, ctypes.c_int, ctypes.c_char_p,
            ctypes.c_char_p, ctypes.POINTER(SampleSpec), ctypes.c_void_p,
            ctypes.POINTER(BufferAttr), ctypes.POINTER(ctypes.c_int)]
        pa.pa_simple_write.argtypes = [ctypes.c_void_p, ctypes.c_char_p,
                                       ctypes.c_size_t, ctypes.c_void_p]
        pa.pa_simple_free.argtypes = [ctypes.c_void_p]
        # PA_SAMPLE_S16LE = 3, S16BE = 4; 80 ms target latency.
        spec = SampleSpec(3 if sys.byteorder == "little" else 4, self.rate, 1)
        auto = 0xFFFFFFFF
        attr = BufferAttr(auto, self.rate * 2 * 80 // 1000, auto, auto, auto)
        err = ctypes.c_int(0)
        handle = pa.pa_simple_new(None, b"luiginesemu", 1, None, b"NES audio",
                                  ctypes.byref(spec), None, ctypes.byref(attr),
                                  ctypes.byref(err))
        if not handle:
            return
        self._pulse = (pa, handle)
        self._backend = "pulse"

    # -- BSD: OSS -----------------------------------------------------------

    def _open_oss(self):
        if not os.path.exists("/dev/dsp"):
            return
        try:
            import fcntl
            fd = os.open("/dev/dsp", os.O_WRONLY)
        except (ImportError, OSError):
            return
        try:
            for request, value in ((0xC0045005, 0x10 if sys.byteorder == "little"
                                    else 0x20),         # SNDCTL_DSP_SETFMT
                                   (0xC0045006, 1),      # SNDCTL_DSP_CHANNELS
                                   (0xC0045002, self.rate)):  # SNDCTL_DSP_SPEED
                fcntl.ioctl(fd, request, value.to_bytes(4, sys.byteorder))
        except OSError:
            os.close(fd)
            return
        self._oss = fd
        self._backend = "oss"

    def _blocking_loop(self):
        """Backends whose write call blocks until the device wants more."""
        while self._alive:
            with self._lock:
                ready = len(self._queue) >= self._MIN_START
            if not ready:
                time.sleep(0.001)
                continue
            pcm = self._take_pcm(self._CHUNK)
            try:
                if self._backend == "pulse":
                    self._pulse[0].pa_simple_write(self._pulse[1], pcm,
                                                   len(pcm), None)
                else:
                    os.write(self._oss, pcm)
            except OSError:
                time.sleep(0.01)

    def _play_loop(self):
        if self._backend == "winmm":
            self._winmm_loop()
        elif self._backend == "alsa":
            self._alsa_loop()
        else:
            self._blocking_loop()


# =============================================================================
#  Controller / Four Score
# =============================================================================

class Controller:
    BTN_A      = 0x01
    BTN_B      = 0x02
    BTN_SELECT = 0x04
    BTN_START  = 0x08
    BTN_UP     = 0x10
    BTN_DOWN   = 0x20
    BTN_LEFT   = 0x40
    BTN_RIGHT  = 0x80
    def __init__(self):
        self.state = 0
        self.shift = 0
        self.strobe = False
    def set_strobe(self, val):
        old = self.strobe
        self.strobe = bool(val & 1)
        if old and not self.strobe:
            self.shift = self.state
    def read(self):
        if self.strobe:
            return self.state & 1
        v = self.shift & 1
        self.shift = (self.shift >> 1) | 0x80
        return v


class FourScore:
    """Four Score adapter: $4016 carries pads 1+3, $4017 carries pads 2+4."""
    _SIG = (0x10, 0x20)

    def __init__(self, pads):
        self.pads = pads
        self.strobe = False
        self.count = [0, 0]
        self.data = [0, 0, 0, 0]

    def set_strobe(self, val):
        strobe = bool(val & 1)
        if strobe or (self.strobe and not strobe):
            self.data = [p.state for p in self.pads]
            self.count = [0, 0]
        self.strobe = strobe

    def read(self, port):
        if self.strobe:
            return self.pads[port].state & 1
        c = self.count[port]
        if c >= 24:
            return 1
        if c < 8:
            byte = self.data[port]
        elif c < 16:
            byte = self.data[2 + port]
        else:
            byte = self._SIG[port]
        self.count[port] = c + 1
        return (byte >> (c & 7)) & 1


# =============================================================================
#  CPU bus
# =============================================================================

class Bus:
    def __init__(self, mapper, ppu, apu, pad1, pad2):
        self.ram = bytearray(2048)
        self.mapper = mapper
        self.ppu = ppu
        self.apu = apu
        self.pad1 = pad1
        self.pad2 = pad2
        self.pad3 = Controller()
        self.pad4 = Controller()
        self.four_score = None
        self.dma_stall = 0
        self.cpu = None
        # "nes": NES-001 front ports (Four Score multitap on D0).
        # "famicom": HVC-001 hardwired pads, P2 microphone on $4016 D2,
        #            expansion-port pads 3/4 on D1 (Hori/HVC 4-player style).
        self.console = "nes"
        self.multitap = False
        self.mic = False
        self.vs_mapper = mapper if hasattr(mapper, "strobe_write") else None

    def set_four_score(self, on):
        self.multitap = bool(on)
        self._wire_multitap()

    def set_console(self, console):
        self.console = "famicom" if console == "famicom" else "nes"
        self._wire_multitap()

    def _wire_multitap(self):
        if self.multitap and self.console == "nes":
            if self.four_score is None:
                self.four_score = FourScore(
                    (self.pad1, self.pad2, self.pad3, self.pad4))
        else:
            self.four_score = None

    def read(self, addr):
        addr &= 0xFFFF
        if addr < 0x2000:
            return self.ram[addr & 0x07FF]
        if addr < 0x4000:
            return self.ppu.reg_read(addr & 7)
        if addr == 0x4015:
            return self.apu.read_status()
        if addr == 0x4016:
            if self.console == "famicom":
                v = 0x40 | self.pad1.read()
                if self.multitap:
                    v |= self.pad3.read() << 1
                if self.mic:
                    v |= 0x04
                return v
            if self.four_score is not None:
                return 0x40 | self.four_score.read(0)
            return 0x40 | self.pad1.read()
        if addr == 0x4017:
            if self.console == "famicom":
                v = 0x40 | self.pad2.read()
                if self.multitap:
                    v |= self.pad4.read() << 1
                return v
            if self.four_score is not None:
                return 0x40 | self.four_score.read(1)
            return 0x40 | self.pad2.read()
        if addr < 0x4018:
            return addr >> 8        # write-only APU ports: open bus
        return self.mapper.cpu_read(addr)

    def write(self, addr, val):
        addr &= 0xFFFF
        val &= 0xFF
        if addr < 0x2000:
            self.ram[addr & 0x07FF] = val
        elif addr < 0x4000:
            self.ppu.reg_write(addr & 7, val)
        elif addr == 0x4014:
            # Sprite DMA: copy immediately, then charge the stall to the CPU.
            base = val << 8
            self.ppu.oam_dma_page(bytes(self.read(base + i) for i in range(256)))
            # 513 cycles, plus one alignment cycle when the write lands on an
            # odd CPU cycle (the write itself is the opcode's last cycle).
            odd = (self.cpu.cycles & 1) if self.cpu is not None else 0
            self.dma_stall += 513 + odd
        elif addr == 0x4016:
            if self.four_score is not None:
                self.four_score.set_strobe(val)
            self.pad1.set_strobe(val)
            self.pad2.set_strobe(val)
            self.pad3.set_strobe(val)
            self.pad4.set_strobe(val)
            if self.vs_mapper is not None:
                self.vs_mapper.strobe_write(val)
        elif addr < 0x4018:
            self.apu.write(addr, val)
        else:
            self.mapper.cpu_write(addr, val)

    def dma_pending(self):
        pass


# =============================================================================
#  6502 CPU
# =============================================================================

def _batch_tables():
    """Addressing mode, operation and base cycles for CPU.run().

    Modes: 0 implied, 1 #imm, 2 zp, 3 zp,X, 4 zp,Y, 5 abs, 6 abs,X, 7 abs,Y,
    8 (zp,X), 9 (zp),Y, 10 relative.  Mode 0 with operation 0 means "use the
    closure table"."""
    mode, oper, cyc = bytearray(256), bytearray(256), bytearray(256)

    def put(op, m, k, n):
        mode[op], oper[op], cyc[op] = m, k, n

    # Read operations: LDA CMP AND ORA EOR ADC SBC over the eight ALU modes.
    for top, k in ((0xA0, 0), (0xC0, 3), (0x20, 4), (0x00, 5), (0x40, 6),
                   (0x60, 7), (0xE0, 8)):
        for low, m, n in ((0x09, 1, 2), (0x05, 2, 3), (0x15, 3, 4), (0x0D, 5, 4),
                          (0x1D, 6, 4), (0x19, 7, 4), (0x01, 8, 6), (0x11, 9, 5)):
            put(top | low, m, k, n)
    for op, m, k, n in (
            (0xA2, 1, 1, 2), (0xA6, 2, 1, 3), (0xB6, 4, 1, 4), (0xAE, 5, 1, 4),
            (0xBE, 7, 1, 4), (0xA0, 1, 2, 2), (0xA4, 2, 2, 3), (0xB4, 3, 2, 4),
            (0xAC, 5, 2, 4), (0xBC, 6, 2, 4), (0xE0, 1, 9, 2), (0xE4, 2, 9, 3),
            (0xEC, 5, 9, 4), (0xC0, 1, 10, 2), (0xC4, 2, 10, 3), (0xCC, 5, 10, 4),
            (0x24, 2, 11, 3), (0x2C, 5, 11, 4),
            # Stores
            (0x85, 2, 24, 3), (0x95, 3, 24, 4), (0x8D, 5, 24, 4),
            (0x9D, 6, 24, 5), (0x99, 7, 24, 5), (0x81, 8, 24, 6),
            (0x91, 9, 24, 6), (0x86, 2, 25, 3), (0x96, 4, 25, 4),
            (0x8E, 5, 25, 4), (0x84, 2, 26, 3), (0x94, 3, 26, 4),
            (0x8C, 5, 26, 4)):
        put(op, m, k, n)
    # Read-modify-write: INC DEC ASL LSR ROL ROR
    for top, k in ((0xE6, 16), (0xC6, 17), (0x06, 18), (0x46, 19),
                   (0x26, 20), (0x66, 21)):
        for add, m, n in ((0, 2, 5), (0x10, 3, 6), (0x08, 5, 6), (0x18, 6, 7)):
            put(top + add, m, k, n)
    # Branches: BNE BEQ BPL BMI BCC BCS BVC BVS
    for k, op in enumerate((0xD0, 0xF0, 0x10, 0x30, 0x90, 0xB0, 0x50, 0x70)):
        put(op, 10, k, 2)
    for k, (op, n) in enumerate((
            (0x4C, 3), (0x20, 6), (0x60, 6), (0x48, 3), (0x68, 4), (0xE8, 2),
            (0xCA, 2), (0xC8, 2), (0x88, 2), (0xAA, 2), (0xA8, 2), (0x8A, 2),
            (0x98, 2), (0x18, 2), (0x38, 2), (0x0A, 2), (0x4A, 2), (0x2A, 2),
            (0x6A, 2), (0xBA, 2), (0x9A, 2), (0xB8, 2), (0xEA, 2)), 1):
        put(op, 0, k, n)
    for op in range(256):
        if not cyc[op]:
            cyc[op] = 4
    return bytes(mode), bytes(oper), bytes(cyc)


class CPU:
    FLAG_C = 0x01
    FLAG_Z = 0x02
    FLAG_I = 0x04
    FLAG_D = 0x08
    FLAG_B = 0x10
    FLAG_U = 0x20
    FLAG_V = 0x40
    FLAG_N = 0x80

    # I flag as sampled by the interrupt poll at the end of the previous
    # instruction.  CLI/SEI/PLP change I after the poll, so their effect on
    # IRQs lands one instruction late (RTI is immediate).
    _irq_mask = 0x04

    # One-byte opcodes (and BRK) fetch and discard the byte that follows them.
    _ONE_BYTE = frozenset((
        0x00, 0x08, 0x0A, 0x18, 0x1A, 0x28, 0x2A, 0x38, 0x3A, 0x40, 0x48,
        0x4A, 0x58, 0x5A, 0x60, 0x68, 0x6A, 0x78, 0x7A, 0x88, 0x8A, 0x98,
        0x9A, 0xA8, 0xAA, 0xB8, 0xBA, 0xC8, 0xCA, 0xD8, 0xDA, 0xE8, 0xEA,
        0xF8, 0xFA,
        0x02, 0x12, 0x22, 0x32, 0x42, 0x52, 0x62, 0x72, 0x92, 0xB2, 0xD2, 0xF2,
    ))

    def __init__(self, bus):
        self.bus = bus
        bus.cpu = self
        self.a = 0
        self.x = 0
        self.y = 0
        self.sp = 0xFD
        self.p = 0x24
        self.pc = 0
        self.cycles = 0
        self.pending_nmi = False
        self.pending_irq = False
        self.jammed = False
        self._mapper = bus.mapper
        self._mapper_cycles = 0
        self._late_mask = False
        self._idle_cache = {}
        self._build_table()

    def reset(self, power=True):
        """Power-on (power=True) or reset-button sequence.

        Power-on: A=X=Y=0, P=$34, SP=$FD.  Reset button: registers keep
        their values, SP is decremented by 3 (three suppressed pushes) and
        I is set.  Both take 7 cycles and load PC from $FFFC.  Returns PC.
        """
        if power:
            self.a = self.x = self.y = 0
            self.sp = 0xFD
            self.p = 0x34
            self.cycles = 7
        else:
            self.sp = (self.sp - 3) & 0xFF
            self.p |= self.FLAG_I
            self.cycles += 7
        self._mapper_cycles = self.cycles
        self._late_mask = False
        lo = self.bus.read(0xFFFC)
        hi = self.bus.read(0xFFFD)
        self.pc = (hi << 8) | lo
        self.pending_nmi = False
        self._irq_mask = 0x04
        self.jammed = False
        return self.pc

    def _dummy(self, addr):
        """Bus read with no use for the value: the 6502 issues these on
        indexed page crosses, indexed stores and RMW.  Only register space
        has read side effects ($2002 vblank ack, $2007 buffer, $4015,
        controller shift), so cartridge/RAM dummies are skipped for speed."""
        if 0x2000 <= addr < 0x4020:
            self.bus.read(addr)

    def _read(self, addr):
        addr &= 0xFFFF
        if addr >= 0x8000:
            return self.bus.mapper.cpu_read(addr) & 0xFF
        return self.bus.read(addr) & 0xFF
    def _write(self, addr, val): self.bus.write(addr, val & 0xFF)
    def _read16(self, addr):
        return self._read(addr) | (self._read((addr + 1) & 0xFFFF) << 8)
    def _read16_bug(self, addr):
        a2 = (addr & 0xFF00) | ((addr + 1) & 0xFF)
        return self._read(addr) | (self._read(a2) << 8)
    def _push(self, val):
        self._write(0x100 | self.sp, val)
        self.sp = (self.sp - 1) & 0xFF
    def _pull(self):
        self.sp = (self.sp + 1) & 0xFF
        return self._read(0x100 | self.sp)
    def _push16(self, val):
        self._push((val >> 8) & 0xFF)
        self._push(val & 0xFF)
    def _pull16(self):
        lo = self._pull()
        hi = self._pull()
        return (hi << 8) | lo
    def _set_zn(self, v):
        v &= 0xFF
        self.p = (self.p & ~(self.FLAG_Z | self.FLAG_N))
        if v == 0: self.p |= self.FLAG_Z
        if v & 0x80: self.p |= self.FLAG_N

    def nmi(self): self.pending_nmi = True

    def _do_nmi(self):
        self._push16(self.pc)
        self._push((self.p | 0x20) & ~self.FLAG_B)
        self.p |= self.FLAG_I
        self._irq_mask = 0x04
        self.pc = self._read(0xFFFA) | (self._read(0xFFFB) << 8)
        self.cycles += 7

    def _do_irq(self):
        self._push16(self.pc)
        self._push((self.p | 0x20) & ~self.FLAG_B)
        self.p |= self.FLAG_I
        self._irq_mask = 0x04
        self.pc = self._read(0xFFFE) | (self._read(0xFFFF) << 8)
        self.cycles += 7

    # Addressing modes
    def _am_imm(self):
        a = self.pc; self.pc = (self.pc + 1) & 0xFFFF; return a, 0
    def _am_zp(self):
        a = self._read(self.pc); self.pc = (self.pc + 1) & 0xFFFF; return a, 0
    def _am_zpx(self):
        a = (self._read(self.pc) + self.x) & 0xFF
        self.pc = (self.pc + 1) & 0xFFFF; return a, 0
    def _am_zpy(self):
        a = (self._read(self.pc) + self.y) & 0xFF
        self.pc = (self.pc + 1) & 0xFFFF; return a, 0
    def _am_abs(self):
        a = self._read16(self.pc); self.pc = (self.pc + 2) & 0xFFFF; return a, 0
    def _indexed(self, base, a, write):
        cross = (base ^ a) & 0xFF00
        if write or cross:
            self._dummy((base & 0xFF00) | (a & 0xFF))
        return 0 if write else (1 if cross else 0)
    def _am_absx(self, write=False):
        base = self._read16(self.pc); self.pc = (self.pc + 2) & 0xFFFF
        a = (base + self.x) & 0xFFFF
        return a, self._indexed(base, a, write)
    def _am_absy(self, write=False):
        base = self._read16(self.pc); self.pc = (self.pc + 2) & 0xFFFF
        a = (base + self.y) & 0xFFFF
        return a, self._indexed(base, a, write)
    def _am_ind(self):
        ptr = self._read16(self.pc); self.pc = (self.pc + 2) & 0xFFFF
        return self._read16_bug(ptr), 0
    def _am_indx(self):
        zp = (self._read(self.pc) + self.x) & 0xFF
        self.pc = (self.pc + 1) & 0xFFFF
        return self._read(zp) | (self._read((zp + 1) & 0xFF) << 8), 0
    def _am_indy(self, write=False):
        zp = self._read(self.pc); self.pc = (self.pc + 1) & 0xFFFF
        base = self._read(zp) | (self._read((zp + 1) & 0xFF) << 8)
        a = (base + self.y) & 0xFFFF
        return a, self._indexed(base, a, write)
    def _am_rel(self):
        d = self._read(self.pc); self.pc = (self.pc + 1) & 0xFFFF
        if d & 0x80: d -= 0x100
        return (self.pc + d) & 0xFFFF, 0

    # Ops
    def _adc_val(self, m):
        c = self.p & 1
        r = self.a + m + c
        v = (~(self.a ^ m) & (self.a ^ r)) & 0x80
        self.p = (self.p & ~(self.FLAG_C | self.FLAG_V)) | (1 if r > 0xFF else 0) | (self.FLAG_V if v else 0)
        self.a = r & 0xFF
        self._set_zn(self.a)
    def _op_adc(self, a): self._adc_val(self._read(a))
    def _op_sbc(self, a): self._adc_val(self._read(a) ^ 0xFF)
    def _op_and(self, a): self.a &= self._read(a); self._set_zn(self.a)
    def _op_ora(self, a): self.a |= self._read(a); self._set_zn(self.a)
    def _op_eor(self, a): self.a ^= self._read(a); self._set_zn(self.a)
    def _op_asl_a(self):
        self.p = (self.p & ~1) | ((self.a >> 7) & 1)
        self.a = (self.a << 1) & 0xFF; self._set_zn(self.a)
    def _op_asl(self, a):
        m = self._read(a); self._write(a, m)
        self.p = (self.p & ~1) | ((m >> 7) & 1)
        m = (m << 1) & 0xFF; self._write(a, m); self._set_zn(m)
    def _op_lsr_a(self):
        self.p = (self.p & ~1) | (self.a & 1); self.a >>= 1; self._set_zn(self.a)
    def _op_lsr(self, a):
        m = self._read(a); self._write(a, m)
        self.p = (self.p & ~1) | (m & 1); m >>= 1; self._write(a, m); self._set_zn(m)
    def _op_rol_a(self):
        c = self.p & 1
        self.p = (self.p & ~1) | ((self.a >> 7) & 1)
        self.a = ((self.a << 1) | c) & 0xFF; self._set_zn(self.a)
    def _op_rol(self, a):
        m = self._read(a); self._write(a, m); c = self.p & 1
        self.p = (self.p & ~1) | ((m >> 7) & 1)
        m = ((m << 1) | c) & 0xFF; self._write(a, m); self._set_zn(m)
    def _op_ror_a(self):
        c = (self.p & 1) << 7
        self.p = (self.p & ~1) | (self.a & 1)
        self.a = (self.a >> 1) | c; self._set_zn(self.a)
    def _op_ror(self, a):
        m = self._read(a); self._write(a, m); c = (self.p & 1) << 7
        self.p = (self.p & ~1) | (m & 1)
        m = (m >> 1) | c; self._write(a, m); self._set_zn(m)
    def _op_bit(self, a):
        m = self._read(a); r = self.a & m
        self.p = (self.p & ~(self.FLAG_Z | self.FLAG_N | self.FLAG_V))
        if r == 0: self.p |= self.FLAG_Z
        self.p |= (m & 0xC0)
    def _op_cmp(self, reg, a):
        m = self._read(a); r = reg - m
        self.p = (self.p & ~1) | (1 if reg >= m else 0)
        self._set_zn(r & 0xFF)
    def _branch(self, cond, target):
        if not cond: return 0
        extra = 2 if (target & 0xFF00) != (self.pc & 0xFF00) else 1
        self._dummy(self.pc)
        if extra == 2:
            self._dummy((self.pc & 0xFF00) | (target & 0xFF))
        self.pc = target
        return extra

    def _build_table(self):
        T = [None] * 256
        def op(c, fn, cy): T[c] = (fn, cy)

        op(0x69, lambda: (self._op_adc(self._am_imm()[0]), 0)[1], 2)
        op(0x65, lambda: (self._op_adc(self._am_zp()[0]), 0)[1], 3)
        op(0x75, lambda: (self._op_adc(self._am_zpx()[0]), 0)[1], 4)
        op(0x6D, lambda: (self._op_adc(self._am_abs()[0]), 0)[1], 4)
        op(0x7D, lambda: (lambda r: (self._op_adc(r[0]), r[1])[1])(self._am_absx()), 4)
        op(0x79, lambda: (lambda r: (self._op_adc(r[0]), r[1])[1])(self._am_absy()), 4)
        op(0x61, lambda: (self._op_adc(self._am_indx()[0]), 0)[1], 6)
        op(0x71, lambda: (lambda r: (self._op_adc(r[0]), r[1])[1])(self._am_indy()), 5)
        op(0xE9, lambda: (self._op_sbc(self._am_imm()[0]), 0)[1], 2)
        op(0xEB, lambda: (self._op_sbc(self._am_imm()[0]), 0)[1], 2)
        op(0xE5, lambda: (self._op_sbc(self._am_zp()[0]), 0)[1], 3)
        op(0xF5, lambda: (self._op_sbc(self._am_zpx()[0]), 0)[1], 4)
        op(0xED, lambda: (self._op_sbc(self._am_abs()[0]), 0)[1], 4)
        op(0xFD, lambda: (lambda r: (self._op_sbc(r[0]), r[1])[1])(self._am_absx()), 4)
        op(0xF9, lambda: (lambda r: (self._op_sbc(r[0]), r[1])[1])(self._am_absy()), 4)
        op(0xE1, lambda: (self._op_sbc(self._am_indx()[0]), 0)[1], 6)
        op(0xF1, lambda: (lambda r: (self._op_sbc(r[0]), r[1])[1])(self._am_indy()), 5)
        op(0x29, lambda: (self._op_and(self._am_imm()[0]), 0)[1], 2)
        op(0x25, lambda: (self._op_and(self._am_zp()[0]), 0)[1], 3)
        op(0x35, lambda: (self._op_and(self._am_zpx()[0]), 0)[1], 4)
        op(0x2D, lambda: (self._op_and(self._am_abs()[0]), 0)[1], 4)
        op(0x3D, lambda: (lambda r: (self._op_and(r[0]), r[1])[1])(self._am_absx()), 4)
        op(0x39, lambda: (lambda r: (self._op_and(r[0]), r[1])[1])(self._am_absy()), 4)
        op(0x21, lambda: (self._op_and(self._am_indx()[0]), 0)[1], 6)
        op(0x31, lambda: (lambda r: (self._op_and(r[0]), r[1])[1])(self._am_indy()), 5)
        op(0x09, lambda: (self._op_ora(self._am_imm()[0]), 0)[1], 2)
        op(0x05, lambda: (self._op_ora(self._am_zp()[0]), 0)[1], 3)
        op(0x15, lambda: (self._op_ora(self._am_zpx()[0]), 0)[1], 4)
        op(0x0D, lambda: (self._op_ora(self._am_abs()[0]), 0)[1], 4)
        op(0x1D, lambda: (lambda r: (self._op_ora(r[0]), r[1])[1])(self._am_absx()), 4)
        op(0x19, lambda: (lambda r: (self._op_ora(r[0]), r[1])[1])(self._am_absy()), 4)
        op(0x01, lambda: (self._op_ora(self._am_indx()[0]), 0)[1], 6)
        op(0x11, lambda: (lambda r: (self._op_ora(r[0]), r[1])[1])(self._am_indy()), 5)
        op(0x49, lambda: (self._op_eor(self._am_imm()[0]), 0)[1], 2)
        op(0x45, lambda: (self._op_eor(self._am_zp()[0]), 0)[1], 3)
        op(0x55, lambda: (self._op_eor(self._am_zpx()[0]), 0)[1], 4)
        op(0x4D, lambda: (self._op_eor(self._am_abs()[0]), 0)[1], 4)
        op(0x5D, lambda: (lambda r: (self._op_eor(r[0]), r[1])[1])(self._am_absx()), 4)
        op(0x59, lambda: (lambda r: (self._op_eor(r[0]), r[1])[1])(self._am_absy()), 4)
        op(0x41, lambda: (self._op_eor(self._am_indx()[0]), 0)[1], 6)
        op(0x51, lambda: (lambda r: (self._op_eor(r[0]), r[1])[1])(self._am_indy()), 5)
        op(0x0A, lambda: (self._op_asl_a(), 0)[1], 2)
        op(0x06, lambda: (self._op_asl(self._am_zp()[0]), 0)[1], 5)
        op(0x16, lambda: (self._op_asl(self._am_zpx()[0]), 0)[1], 6)
        op(0x0E, lambda: (self._op_asl(self._am_abs()[0]), 0)[1], 6)
        op(0x1E, lambda: (self._op_asl(self._am_absx(True)[0]), 0)[1], 7)
        op(0x4A, lambda: (self._op_lsr_a(), 0)[1], 2)
        op(0x46, lambda: (self._op_lsr(self._am_zp()[0]), 0)[1], 5)
        op(0x56, lambda: (self._op_lsr(self._am_zpx()[0]), 0)[1], 6)
        op(0x4E, lambda: (self._op_lsr(self._am_abs()[0]), 0)[1], 6)
        op(0x5E, lambda: (self._op_lsr(self._am_absx(True)[0]), 0)[1], 7)
        op(0x2A, lambda: (self._op_rol_a(), 0)[1], 2)
        op(0x26, lambda: (self._op_rol(self._am_zp()[0]), 0)[1], 5)
        op(0x36, lambda: (self._op_rol(self._am_zpx()[0]), 0)[1], 6)
        op(0x2E, lambda: (self._op_rol(self._am_abs()[0]), 0)[1], 6)
        op(0x3E, lambda: (self._op_rol(self._am_absx(True)[0]), 0)[1], 7)
        op(0x6A, lambda: (self._op_ror_a(), 0)[1], 2)
        op(0x66, lambda: (self._op_ror(self._am_zp()[0]), 0)[1], 5)
        op(0x76, lambda: (self._op_ror(self._am_zpx()[0]), 0)[1], 6)
        op(0x6E, lambda: (self._op_ror(self._am_abs()[0]), 0)[1], 6)
        op(0x7E, lambda: (self._op_ror(self._am_absx(True)[0]), 0)[1], 7)
        op(0x24, lambda: (self._op_bit(self._am_zp()[0]), 0)[1], 3)
        op(0x2C, lambda: (self._op_bit(self._am_abs()[0]), 0)[1], 4)

        def _lda(a): self.a = self._read(a); self._set_zn(self.a)
        def _ldx(a): self.x = self._read(a); self._set_zn(self.x)
        def _ldy(a): self.y = self._read(a); self._set_zn(self.y)
        op(0xA9, lambda: (_lda(self._am_imm()[0]), 0)[1], 2)
        op(0xA5, lambda: (_lda(self._am_zp()[0]), 0)[1], 3)
        op(0xB5, lambda: (_lda(self._am_zpx()[0]), 0)[1], 4)
        op(0xAD, lambda: (_lda(self._am_abs()[0]), 0)[1], 4)
        op(0xBD, lambda: (lambda r: (_lda(r[0]), r[1])[1])(self._am_absx()), 4)
        op(0xB9, lambda: (lambda r: (_lda(r[0]), r[1])[1])(self._am_absy()), 4)
        op(0xA1, lambda: (_lda(self._am_indx()[0]), 0)[1], 6)
        op(0xB1, lambda: (lambda r: (_lda(r[0]), r[1])[1])(self._am_indy()), 5)
        op(0xA2, lambda: (_ldx(self._am_imm()[0]), 0)[1], 2)
        op(0xA6, lambda: (_ldx(self._am_zp()[0]), 0)[1], 3)
        op(0xB6, lambda: (_ldx(self._am_zpy()[0]), 0)[1], 4)
        op(0xAE, lambda: (_ldx(self._am_abs()[0]), 0)[1], 4)
        op(0xBE, lambda: (lambda r: (_ldx(r[0]), r[1])[1])(self._am_absy()), 4)
        op(0xA0, lambda: (_ldy(self._am_imm()[0]), 0)[1], 2)
        op(0xA4, lambda: (_ldy(self._am_zp()[0]), 0)[1], 3)
        op(0xB4, lambda: (_ldy(self._am_zpx()[0]), 0)[1], 4)
        op(0xAC, lambda: (_ldy(self._am_abs()[0]), 0)[1], 4)
        op(0xBC, lambda: (lambda r: (_ldy(r[0]), r[1])[1])(self._am_absx()), 4)
        op(0x85, lambda: (self._write(self._am_zp()[0], self.a), 0)[1], 3)
        op(0x95, lambda: (self._write(self._am_zpx()[0], self.a), 0)[1], 4)
        op(0x8D, lambda: (self._write(self._am_abs()[0], self.a), 0)[1], 4)
        op(0x9D, lambda: (self._write(self._am_absx(True)[0], self.a), 0)[1], 5)
        op(0x99, lambda: (self._write(self._am_absy(True)[0], self.a), 0)[1], 5)
        op(0x81, lambda: (self._write(self._am_indx()[0], self.a), 0)[1], 6)
        op(0x91, lambda: (self._write(self._am_indy(True)[0], self.a), 0)[1], 6)
        op(0x86, lambda: (self._write(self._am_zp()[0], self.x), 0)[1], 3)
        op(0x96, lambda: (self._write(self._am_zpy()[0], self.x), 0)[1], 4)
        op(0x8E, lambda: (self._write(self._am_abs()[0], self.x), 0)[1], 4)
        op(0x84, lambda: (self._write(self._am_zp()[0], self.y), 0)[1], 3)
        op(0x94, lambda: (self._write(self._am_zpx()[0], self.y), 0)[1], 4)
        op(0x8C, lambda: (self._write(self._am_abs()[0], self.y), 0)[1], 4)

        def _tax(): self.x = self.a; self._set_zn(self.x)
        def _tay(): self.y = self.a; self._set_zn(self.y)
        def _txa(): self.a = self.x; self._set_zn(self.a)
        def _tya(): self.a = self.y; self._set_zn(self.a)
        def _tsx(): self.x = self.sp; self._set_zn(self.x)
        def _txs(): self.sp = self.x
        op(0xAA, lambda: (_tax(), 0)[1], 2)
        op(0xA8, lambda: (_tay(), 0)[1], 2)
        op(0x8A, lambda: (_txa(), 0)[1], 2)
        op(0x98, lambda: (_tya(), 0)[1], 2)
        op(0xBA, lambda: (_tsx(), 0)[1], 2)
        op(0x9A, lambda: (_txs(), 0)[1], 2)

        op(0x48, lambda: (self._push(self.a), 0)[1], 3)
        op(0x08, lambda: (self._push(self.p | 0x30), 0)[1], 3)
        def _pla():
            self.a = self._pull(); self._set_zn(self.a)
        op(0x68, lambda: (_pla(), 0)[1], 4)
        def _plp(): self.p = (self._pull() & ~0x10) | 0x20
        op(0x28, lambda: (_plp(), 0)[1], 4)

        def _inc(a):
            m = self._read(a); self._write(a, m)
            m = (m + 1) & 0xFF; self._write(a, m); self._set_zn(m)
        def _dec(a):
            m = self._read(a); self._write(a, m)
            m = (m - 1) & 0xFF; self._write(a, m); self._set_zn(m)
        op(0xE6, lambda: (_inc(self._am_zp()[0]), 0)[1], 5)
        op(0xF6, lambda: (_inc(self._am_zpx()[0]), 0)[1], 6)
        op(0xEE, lambda: (_inc(self._am_abs()[0]), 0)[1], 6)
        op(0xFE, lambda: (_inc(self._am_absx(True)[0]), 0)[1], 7)
        op(0xC6, lambda: (_dec(self._am_zp()[0]), 0)[1], 5)
        op(0xD6, lambda: (_dec(self._am_zpx()[0]), 0)[1], 6)
        op(0xCE, lambda: (_dec(self._am_abs()[0]), 0)[1], 6)
        op(0xDE, lambda: (_dec(self._am_absx(True)[0]), 0)[1], 7)
        def _inx(): self.x = (self.x + 1) & 0xFF; self._set_zn(self.x)
        def _dex(): self.x = (self.x - 1) & 0xFF; self._set_zn(self.x)
        def _iny(): self.y = (self.y + 1) & 0xFF; self._set_zn(self.y)
        def _dey(): self.y = (self.y - 1) & 0xFF; self._set_zn(self.y)
        op(0xE8, lambda: (_inx(), 0)[1], 2)
        op(0xCA, lambda: (_dex(), 0)[1], 2)
        op(0xC8, lambda: (_iny(), 0)[1], 2)
        op(0x88, lambda: (_dey(), 0)[1], 2)

        op(0xC9, lambda: (self._op_cmp(self.a, self._am_imm()[0]), 0)[1], 2)
        op(0xC5, lambda: (self._op_cmp(self.a, self._am_zp()[0]), 0)[1], 3)
        op(0xD5, lambda: (self._op_cmp(self.a, self._am_zpx()[0]), 0)[1], 4)
        op(0xCD, lambda: (self._op_cmp(self.a, self._am_abs()[0]), 0)[1], 4)
        op(0xDD, lambda: (lambda r: (self._op_cmp(self.a, r[0]), r[1])[1])(self._am_absx()), 4)
        op(0xD9, lambda: (lambda r: (self._op_cmp(self.a, r[0]), r[1])[1])(self._am_absy()), 4)
        op(0xC1, lambda: (self._op_cmp(self.a, self._am_indx()[0]), 0)[1], 6)
        op(0xD1, lambda: (lambda r: (self._op_cmp(self.a, r[0]), r[1])[1])(self._am_indy()), 5)
        op(0xE0, lambda: (self._op_cmp(self.x, self._am_imm()[0]), 0)[1], 2)
        op(0xE4, lambda: (self._op_cmp(self.x, self._am_zp()[0]), 0)[1], 3)
        op(0xEC, lambda: (self._op_cmp(self.x, self._am_abs()[0]), 0)[1], 4)
        op(0xC0, lambda: (self._op_cmp(self.y, self._am_imm()[0]), 0)[1], 2)
        op(0xC4, lambda: (self._op_cmp(self.y, self._am_zp()[0]), 0)[1], 3)
        op(0xCC, lambda: (self._op_cmp(self.y, self._am_abs()[0]), 0)[1], 4)

        op(0x10, lambda: self._branch(not (self.p & self.FLAG_N), self._am_rel()[0]), 2)
        op(0x30, lambda: self._branch(bool(self.p & self.FLAG_N), self._am_rel()[0]), 2)
        op(0x50, lambda: self._branch(not (self.p & self.FLAG_V), self._am_rel()[0]), 2)
        op(0x70, lambda: self._branch(bool(self.p & self.FLAG_V), self._am_rel()[0]), 2)
        op(0x90, lambda: self._branch(not (self.p & self.FLAG_C), self._am_rel()[0]), 2)
        op(0xB0, lambda: self._branch(bool(self.p & self.FLAG_C), self._am_rel()[0]), 2)
        op(0xD0, lambda: self._branch(not (self.p & self.FLAG_Z), self._am_rel()[0]), 2)
        op(0xF0, lambda: self._branch(bool(self.p & self.FLAG_Z), self._am_rel()[0]), 2)

        def _jmp_abs():
            self.pc = self._am_abs()[0]
        def _jmp_ind():
            self.pc = self._am_ind()[0]
        def _jsr():
            a = self._am_abs()[0]
            self._push16((self.pc - 1) & 0xFFFF)
            self.pc = a
        def _rts():
            self.pc = self._pull16()
            self._dummy(self.pc)
            self.pc = (self.pc + 1) & 0xFFFF
        def _rti():
            self.p = (self._pull() & ~0x10) | 0x20
            self.pc = self._pull16()
        op(0x4C, lambda: (_jmp_abs(), 0)[1], 3)
        op(0x6C, lambda: (_jmp_ind(), 0)[1], 5)
        op(0x20, lambda: (_jsr(), 0)[1], 6)
        op(0x60, lambda: (_rts(), 0)[1], 6)
        op(0x40, lambda: (_rti(), 0)[1], 6)

        def _clc(): self.p &= ~self.FLAG_C
        def _sec(): self.p |= self.FLAG_C
        def _cli(): self.p &= ~self.FLAG_I
        def _sei(): self.p |= self.FLAG_I
        def _clv(): self.p &= ~self.FLAG_V
        def _cld(): self.p &= ~self.FLAG_D
        def _sed(): self.p |= self.FLAG_D
        op(0x18, lambda: (_clc(), 0)[1], 2)
        op(0x38, lambda: (_sec(), 0)[1], 2)
        op(0x58, lambda: (_cli(), 0)[1], 2)
        op(0x78, lambda: (_sei(), 0)[1], 2)
        op(0xB8, lambda: (_clv(), 0)[1], 2)
        op(0xD8, lambda: (_cld(), 0)[1], 2)
        op(0xF8, lambda: (_sed(), 0)[1], 2)

        # NOPs (official + common unofficial)
        for c in (0xEA, 0x1A, 0x3A, 0x5A, 0x7A, 0xDA, 0xFA):
            op(c, lambda: 0, 2)
        for c in (0x80, 0x82, 0x89, 0xC2, 0xE2):
            op(c, lambda: (self._am_imm(), 0)[1], 2)
        for c in (0x04, 0x44, 0x64):
            op(c, lambda: (self._am_zp(), 0)[1], 3)
        for c in (0x14, 0x34, 0x54, 0x74, 0xD4, 0xF4):
            op(c, lambda: (self._am_zpx(), 0)[1], 4)
        # The absolute NOPs still perform the operand read on the bus.
        op(0x0C, lambda: (self._dummy(self._am_abs()[0]), 0)[1], 4)
        for c in (0x1C, 0x3C, 0x5C, 0x7C, 0xDC, 0xFC):
            op(c, lambda: (lambda r: (self._dummy(r[0]), r[1])[1])(self._am_absx()), 4)

        def _brk():
            self.pc = (self.pc + 1) & 0xFFFF
            self._push16(self.pc)
            self._push(self.p | 0x30)
            self.p |= self.FLAG_I
            self.pc = self._read(0xFFFE) | (self._read(0xFFFF) << 8)
        op(0x00, lambda: (_brk(), 0)[1], 7)

        # ---- unofficial opcodes (complete 2A03 set) ----
        def _slo(a):
            m = self._read(a); self._write(a, m)
            self.p = (self.p & ~1) | (m >> 7)
            m = (m << 1) & 0xFF; self._write(a, m)
            self.a |= m; self._set_zn(self.a)
        def _rla(a):
            m = self._read(a); self._write(a, m); c = self.p & 1
            self.p = (self.p & ~1) | (m >> 7)
            m = ((m << 1) | c) & 0xFF; self._write(a, m)
            self.a &= m; self._set_zn(self.a)
        def _sre(a):
            m = self._read(a); self._write(a, m)
            self.p = (self.p & ~1) | (m & 1)
            m >>= 1; self._write(a, m)
            self.a ^= m; self._set_zn(self.a)
        def _rra(a):
            m = self._read(a); self._write(a, m); c = (self.p & 1) << 7
            self.p = (self.p & ~1) | (m & 1)
            m = (m >> 1) | c; self._write(a, m)
            self._adc_val(m)
        def _dcp(a):
            m = self._read(a); self._write(a, m)
            m = (m - 1) & 0xFF; self._write(a, m)
            self.p = (self.p & ~1) | (1 if self.a >= m else 0)
            self._set_zn((self.a - m) & 0xFF)
        def _isc(a):
            m = self._read(a); self._write(a, m)
            m = (m + 1) & 0xFF; self._write(a, m)
            self._adc_val(m ^ 0xFF)
        rmw_modes = (
            (lambda: self._am_zp()[0], 5), (lambda: self._am_zpx()[0], 6),
            (lambda: self._am_abs()[0], 6), (lambda: self._am_absx(True)[0], 7),
            (lambda: self._am_absy(True)[0], 7), (lambda: self._am_indx()[0], 8),
            (lambda: self._am_indy(True)[0], 8),
        )
        for fn, codes in ((_slo, (0x07, 0x17, 0x0F, 0x1F, 0x1B, 0x03, 0x13)),
                          (_rla, (0x27, 0x37, 0x2F, 0x3F, 0x3B, 0x23, 0x33)),
                          (_sre, (0x47, 0x57, 0x4F, 0x5F, 0x5B, 0x43, 0x53)),
                          (_rra, (0x67, 0x77, 0x6F, 0x7F, 0x7B, 0x63, 0x73)),
                          (_dcp, (0xC7, 0xD7, 0xCF, 0xDF, 0xDB, 0xC3, 0xD3)),
                          (_isc, (0xE7, 0xF7, 0xEF, 0xFF, 0xFB, 0xE3, 0xF3))):
            for code, (am, cy) in zip(codes, rmw_modes):
                op(code, (lambda f=fn, am=am: (f(am()), 0)[1]), cy)

        def _lax(a): self.a = self.x = self._read(a); self._set_zn(self.a)
        op(0xA7, lambda: (_lax(self._am_zp()[0]), 0)[1], 3)
        op(0xB7, lambda: (_lax(self._am_zpy()[0]), 0)[1], 4)
        op(0xAF, lambda: (_lax(self._am_abs()[0]), 0)[1], 4)
        op(0xBF, lambda: (lambda r: (_lax(r[0]), r[1])[1])(self._am_absy()), 4)
        op(0xA3, lambda: (_lax(self._am_indx()[0]), 0)[1], 6)
        op(0xB3, lambda: (lambda r: (_lax(r[0]), r[1])[1])(self._am_indy()), 5)
        op(0x87, lambda: (self._write(self._am_zp()[0], self.a & self.x), 0)[1], 3)
        op(0x97, lambda: (self._write(self._am_zpy()[0], self.a & self.x), 0)[1], 4)
        op(0x8F, lambda: (self._write(self._am_abs()[0], self.a & self.x), 0)[1], 4)
        op(0x83, lambda: (self._write(self._am_indx()[0], self.a & self.x), 0)[1], 6)

        def _imm(): return self._read(self._am_imm()[0])
        def _anc():
            self.a &= _imm(); self._set_zn(self.a)
            self.p = (self.p & ~1) | (self.a >> 7)
        def _alr():
            self.a &= _imm(); self._op_lsr_a()
        def _arr():
            self.a &= _imm()
            self.a = (self.a >> 1) | ((self.p & 1) << 7)
            self._set_zn(self.a)
            b6 = (self.a >> 6) & 1; b5 = (self.a >> 5) & 1
            self.p = (self.p & ~(self.FLAG_C | self.FLAG_V)) | b6 | ((b6 ^ b5) << 6)
        def _axs():
            r = (self.a & self.x) - _imm()
            self.p = (self.p & ~1) | (1 if r >= 0 else 0)
            self.x = r & 0xFF; self._set_zn(self.x)
        def _xaa():
            self.a = (self.a | 0xEE) & self.x & _imm(); self._set_zn(self.a)
        def _lxa():
            # LXA/ATX: the analog "magic" OR is $FF on 2A03 parts, so
            # A = X = imm (what blargg's instr_test expects).
            self.a = self.x = (self.a | 0xFF) & _imm(); self._set_zn(self.a)
        op(0x0B, lambda: (_anc(), 0)[1], 2)
        op(0x2B, lambda: (_anc(), 0)[1], 2)
        op(0x4B, lambda: (_alr(), 0)[1], 2)
        op(0x6B, lambda: (_arr(), 0)[1], 2)
        op(0xCB, lambda: (_axs(), 0)[1], 2)
        op(0x8B, lambda: (_xaa(), 0)[1], 2)
        op(0xAB, lambda: (_lxa(), 0)[1], 2)

        def _sh(value, base, index):
            addr = (base + index) & 0xFFFF
            self._dummy((base & 0xFF00) | (addr & 0xFF))
            val = value & (((base >> 8) + 1) & 0xFF)
            if (base ^ addr) & 0xFF00:
                addr = (val << 8) | (addr & 0xFF)
            self._write(addr, val)
        def _abs_base():
            b = self._read16(self.pc); self.pc = (self.pc + 2) & 0xFFFF; return b
        def _shy(): _sh(self.y, _abs_base(), self.x)
        def _shx(): _sh(self.x, _abs_base(), self.y)
        def _sha_abs(): _sh(self.a & self.x, _abs_base(), self.y)
        def _sha_ind():
            zp = self._read(self.pc); self.pc = (self.pc + 1) & 0xFFFF
            base = self._read(zp) | (self._read((zp + 1) & 0xFF) << 8)
            _sh(self.a & self.x, base, self.y)
        def _tas():
            self.sp = self.a & self.x; _sh(self.sp, _abs_base(), self.y)
        def _las():
            a, extra = self._am_absy()
            v = self._read(a) & self.sp
            self.a = self.x = self.sp = v; self._set_zn(v)
            return extra
        op(0x9C, lambda: (_shy(), 0)[1], 5)
        op(0x9E, lambda: (_shx(), 0)[1], 5)
        op(0x9F, lambda: (_sha_abs(), 0)[1], 5)
        op(0x93, lambda: (_sha_ind(), 0)[1], 6)
        op(0x9B, lambda: (_tas(), 0)[1], 5)
        op(0xBB, _las, 4)

        def _jam():
            # KIL/STP: the core stops fetching until reset; step() then idles.
            self.jammed = True
        for c in (0x02, 0x12, 0x22, 0x32, 0x42, 0x52,
                  0x62, 0x72, 0x92, 0xB2, 0xD2, 0xF2):
            op(c, lambda: (_jam(), 0)[1], 11)

        missing = [i for i, e in enumerate(T) if e is None]
        assert not missing, "unimplemented opcodes: %r" % missing
        self._table = T

    def step(self):
        apu = self.bus.apu
        if self.bus.mapper.needs_cpu_clock:
            self._clock_mapper(self.bus.mapper)
        if self.jammed:
            # A halted 2A03 ignores NMI and IRQ; only time passes.
            self.cycles += 2
            apu.clock(2)
            return 2
        if self.pending_nmi:
            self.pending_nmi = False
            self._do_nmi()
            apu.clock(7)
            return 7
        if not self._irq_mask and (self._mapper.irq_pending
                                    or apu.frame_irq_pending
                                    or apu.dmc.irq_pending):
            self._do_irq()
            apu.clock(7)
            return 7
        if self.bus.dma_stall:
            stalled = self.bus.dma_stall
            self.bus.dma_stall = 0
            self.cycles += stalled
            apu.clock(stalled)
            return stalled
        bus = self.bus
        if self.pc >= 0x8000:
            opcode = bus.mapper.cpu_read(self.pc) & 0xFF
        else:
            opcode = bus.read(self.pc) & 0xFF
            if opcode in self._ONE_BYTE:
                self._dummy(self.pc + 1)
        self.pc = (self.pc + 1) & 0xFFFF
        p_before = self.p

        # Hot-path official opcodes.  Keeping these directly in the dispatch
        # loop avoids several lambda/addressing-mode calls for the operations
        # that dominate commercial NES games; uncommon and unofficial opcodes
        # still use the complete table below.
        code_read = (bus.mapper.cpu_read if 0x8000 <= self.pc < 0xFFFF
                     else bus.read)
        cy = 0
        if opcode == 0x4C:  # JMP absolute
            lo = code_read(self.pc)
            hi = code_read((self.pc + 1) & 0xFFFF)
            self.pc = (hi << 8) | lo
            cy = 3
        elif opcode == 0xEA:  # NOP
            cy = 2
        elif opcode in (0xA9, 0xA2, 0xA0):  # LDA/LDX/LDY immediate
            value = code_read(self.pc)
            self.pc = (self.pc + 1) & 0xFFFF
            if opcode == 0xA9:
                self.a = value
            elif opcode == 0xA2:
                self.x = value
            else:
                self.y = value
            self._set_zn(value)
            cy = 2
        elif opcode in (0xA5, 0xB5):  # LDA zp/zp,X
            addr = code_read(self.pc)
            self.pc = (self.pc + 1) & 0xFFFF
            if opcode == 0xB5:
                addr = (addr + self.x) & 0xFF
            self.a = bus.read(addr)
            self._set_zn(self.a)
            cy = 4 if opcode == 0xB5 else 3
        elif opcode in (0xAD, 0xBD, 0xB9):  # LDA abs/abs,X/abs,Y
            lo = code_read(self.pc)
            hi = code_read((self.pc + 1) & 0xFFFF)
            self.pc = (self.pc + 2) & 0xFFFF
            base = (hi << 8) | lo
            index = self.x if opcode == 0xBD else (self.y if opcode == 0xB9 else 0)
            addr = (base + index) & 0xFFFF
            if (base ^ addr) & 0xFF00:
                self._dummy((base & 0xFF00) | (addr & 0xFF))
            self.a = bus.read(addr)
            self._set_zn(self.a)
            cy = 4 + (1 if opcode != 0xAD and (base ^ addr) & 0xFF00 else 0)
        elif opcode == 0xB1:  # LDA (zp),Y
            zp = code_read(self.pc)
            self.pc = (self.pc + 1) & 0xFFFF
            base = bus.read(zp) | (bus.read((zp + 1) & 0xFF) << 8)
            addr = (base + self.y) & 0xFFFF
            if (base ^ addr) & 0xFF00:
                self._dummy((base & 0xFF00) | (addr & 0xFF))
            self.a = bus.read(addr)
            self._set_zn(self.a)
            cy = 5 + (1 if (base ^ addr) & 0xFF00 else 0)
        elif opcode in (0x85, 0x95):  # STA zp/zp,X
            addr = code_read(self.pc)
            self.pc = (self.pc + 1) & 0xFFFF
            if opcode == 0x95:
                addr = (addr + self.x) & 0xFF
            bus.write(addr, self.a)
            cy = 4 if opcode == 0x95 else 3
        elif opcode in (0x8D, 0x9D, 0x99):  # STA abs/abs,X/abs,Y
            lo = code_read(self.pc)
            hi = code_read((self.pc + 1) & 0xFFFF)
            self.pc = (self.pc + 2) & 0xFFFF
            index = self.x if opcode == 0x9D else (self.y if opcode == 0x99 else 0)
            base = (hi << 8) | lo
            addr = (base + index) & 0xFFFF
            if opcode != 0x8D:
                self._dummy((base & 0xFF00) | (addr & 0xFF))
            bus.write(addr, self.a)
            cy = 5 if opcode != 0x8D else 4
        elif opcode == 0x91:  # STA (zp),Y
            zp = code_read(self.pc)
            self.pc = (self.pc + 1) & 0xFFFF
            base = bus.read(zp) | (bus.read((zp + 1) & 0xFF) << 8)
            addr = (base + self.y) & 0xFFFF
            self._dummy((base & 0xFF00) | (addr & 0xFF))
            bus.write(addr, self.a)
            cy = 6
        elif opcode in (0xE8, 0xCA, 0xC8, 0x88):
            if opcode == 0xE8:
                self.x = (self.x + 1) & 0xFF
                value = self.x
            elif opcode == 0xCA:
                self.x = (self.x - 1) & 0xFF
                value = self.x
            elif opcode == 0xC8:
                self.y = (self.y + 1) & 0xFF
                value = self.y
            else:
                self.y = (self.y - 1) & 0xFF
                value = self.y
            self._set_zn(value)
            cy = 2
        elif opcode in (0xAA, 0x8A, 0xA8, 0x98, 0xBA, 0x9A):
            if opcode == 0xAA:
                self.x = self.a; value = self.x
            elif opcode == 0x8A:
                self.a = self.x; value = self.a
            elif opcode == 0xA8:
                self.y = self.a; value = self.y
            elif opcode == 0x98:
                self.a = self.y; value = self.a
            elif opcode == 0xBA:
                self.x = self.sp; value = self.x
            else:
                self.sp = self.x; value = None
            if value is not None:
                self._set_zn(value)
            cy = 2
        elif opcode in (0x09, 0x29, 0x49, 0x69, 0xE9, 0xC9, 0xE0, 0xC0):
            operand_addr = self.pc
            value = code_read(operand_addr)
            self.pc = (self.pc + 1) & 0xFFFF
            if opcode == 0x09:
                self.a |= value; self._set_zn(self.a)
            elif opcode == 0x29:
                self.a &= value; self._set_zn(self.a)
            elif opcode == 0x49:
                self.a ^= value; self._set_zn(self.a)
            elif opcode == 0x69:
                self._op_adc(operand_addr)
            elif opcode == 0xE9:
                self._op_sbc(operand_addr)
            elif opcode == 0xC9:
                self._op_cmp(self.a, operand_addr)
            elif opcode == 0xE0:
                self._op_cmp(self.x, operand_addr)
            else:
                self._op_cmp(self.y, operand_addr)
            cy = 2
        elif opcode in (0x10, 0x30, 0x50, 0x70, 0x90, 0xB0, 0xD0, 0xF0):
            offset = code_read(self.pc)
            self.pc = (self.pc + 1) & 0xFFFF
            condition = (
                not (self.p & self.FLAG_N) if opcode == 0x10 else
                bool(self.p & self.FLAG_N) if opcode == 0x30 else
                not (self.p & self.FLAG_V) if opcode == 0x50 else
                bool(self.p & self.FLAG_V) if opcode == 0x70 else
                not (self.p & self.FLAG_C) if opcode == 0x90 else
                bool(self.p & self.FLAG_C) if opcode == 0xB0 else
                not (self.p & self.FLAG_Z) if opcode == 0xD0 else
                bool(self.p & self.FLAG_Z)
            )
            cy = 2
            if condition:
                old_pc = self.pc
                signed = offset - 256 if offset & 0x80 else offset
                self.pc = (self.pc + signed) & 0xFFFF
                cy += 1 + (1 if (old_pc ^ self.pc) & 0xFF00 else 0)
                if old_pc < 0x8000:
                    self._dummy(old_pc)
                    if cy == 4:
                        self._dummy((old_pc & 0xFF00) | (self.pc & 0xFF))
        elif opcode in (0x18, 0x38, 0x58, 0x78, 0xB8, 0xD8, 0xF8):
            if opcode == 0x18: self.p &= ~self.FLAG_C
            elif opcode == 0x38: self.p |= self.FLAG_C
            elif opcode == 0x58: self.p &= ~self.FLAG_I
            elif opcode == 0x78: self.p |= self.FLAG_I
            elif opcode == 0xB8: self.p &= ~self.FLAG_V
            elif opcode == 0xD8: self.p &= ~self.FLAG_D
            else: self.p |= self.FLAG_D
            cy = 2
        elif opcode == 0x20:  # JSR
            lo = code_read(self.pc)
            hi = code_read((self.pc + 1) & 0xFFFF)
            self._push16((self.pc + 1) & 0xFFFF)
            self.pc = (hi << 8) | lo
            cy = 6
        elif opcode == 0x60:  # RTS
            self.pc = self._pull16()
            self._dummy(self.pc)
            self.pc = (self.pc + 1) & 0xFFFF
            cy = 6

        if not cy:
            fn, base_cy = self._table[opcode]
            cy = base_cy + (fn() or 0)
        # Latch I for the next interrupt poll (CLI/SEI/PLP poll before
        # their flag change takes effect).
        if opcode == 0x58 or opcode == 0x78 or opcode == 0x28:
            self._irq_mask = p_before & 0x04
        else:
            self._irq_mask = self.p & 0x04
        self.cycles += cy
        apu.clock(cy)
        return cy

    # -- batch interpreter -----------------------------------------------------
    # step() executes exactly one instruction and stays the reference path.
    # run() executes a whole slice of a scanline with the registers in locals:
    # the opcode is split into an addressing mode and an operation through the
    # two tables below, so every documented opcode is covered without a
    # 256-way dispatch.  Rare opcodes drop into the complete closure table.
    _MODE, _OPER, _CYC = _batch_tables()

    def _code_page(self, pc):
        """(buffer, first address, limit) for fast fetches around pc."""
        m = self.bus.mapper
        if pc >= 0x8000:
            if m.plain_prg:
                base = pc & 0xE000
                return m.prg_pages[(pc >> 13) & 3], base, base + 0x1FFE
        elif pc < 0x2000:
            base = pc & 0x1800
            return self.bus.ram, base, base + 0x7FE
        elif pc >= 0x6000:
            page = m.ram_page()
            if page is not None:
                return page, 0x6000, 0x7FFE
        return None

    def _idle_loop(self, code, start, end):
        """Cycle length of a pure polling loop code[start:end], else 0.

        A loop that only loads, masks and compares without storing cannot end
        before the next interrupt or PPU status change, so run() may skip
        ahead in whole iterations.  Negative means that $2002 is polled."""
        total = 0
        status = False
        i = start
        while i < end:
            op = code[i]
            if op in (0xA5, 0xA6, 0xA4, 0xC5, 0xE4, 0xC4, 0x24):
                total += 3
                i += 2
            elif op in (0xA9, 0xA2, 0xA0, 0xC9, 0xE0, 0xC0, 0x29, 0x09):
                total += 2
                i += 2
            elif op in (0xAD, 0xAE, 0xAC, 0x2C, 0xCD):
                a = code[i + 1] | (code[i + 2] << 8)
                if a == 0x2002:
                    status = True
                elif a >= 0x2000:
                    return 0
                total += 4
                i += 3
            elif op in (0xEA, 0x18, 0x38, 0xB8):
                total += 2
                i += 1
            else:
                return 0
        if i != end:
            return 0
        return -total if status else total

    def run(self, until):
        """Execute until self.cycles >= until; interrupts are polled exactly
        as step() does.  Returns the number of cycles spent."""
        began = self.cycles
        bus = self.bus
        apu = bus.apu
        ppu = bus.ppu
        ram = bus.ram
        MODE, OPER, CYC = self._MODE, self._OPER, self._CYC
        table = self._table
        idle = self._idle_cache
        while self.cycles < until:
            mapper = bus.mapper
            if mapper.needs_cpu_clock:
                self._clock_mapper(mapper)
            now = self.cycles
            due = apu.next_event()
            if now >= due:
                apu.run_to(now)
                due = apu.next_event()
            if bus.dma_stall:
                n = bus.dma_stall
                bus.dma_stall = 0
                self.cycles = now + n
                continue
            if self.jammed:
                # A halted 2A03 ignores NMI and IRQ; only time passes.
                self.cycles = max(now + 2, int(until) + 1)
                continue
            if self.pending_nmi:
                self.pending_nmi = False
                self._do_nmi()
                continue
            stop = until if until < due else due
            if mapper.irq_pending or apu.frame_irq_pending or apu.dmc.irq_pending:
                if not self._irq_mask:
                    self._do_irq()
                    continue
                if not self.p & 0x04:
                    stop = now + 1          # CLI/PLP: one more instruction
            if mapper.needs_cpu_clock:
                n = now + mapper.next_irq()
                if n < stop:
                    stop = n
            page = self._code_page(self.pc)
            if page is None or self.pc >= page[2] or not mapper.plain_prg:
                self.step()
                continue
            code, base, limit = page
            pages = mapper.prg_pages
            read = bus.read
            write = bus.write
            wram = mapper.ram_page()
            wram_w = wram if mapper.prg_ram_writable else None
            a, x, y, sp, pc = self.a, self.x, self.y, self.sp, self.pc
            p = self.p
            c = p & 1
            nz = 0 if p & 0x02 else ((p & 0x80) or 1)
            if p & 0x82 == 0x82:
                nz = 0x100              # Z and N together (PLP/RTI/BIT only)
            p &= 0x7C
            cyc = now
            while cyc < stop:
                if not base <= pc < limit:
                    # Page change, or an instruction that may straddle one.
                    page = self._code_page(pc)
                    if page is None or pc >= page[2]:
                        break
                    code, base, limit = page
                i = pc - base
                op = code[i]
                m = MODE[op]
                cy = CYC[op]
                k = OPER[op]
                # ---- operand address -------------------------------------------
                if m == 1:
                    pc += 2
                    v = code[i + 1]
                elif m == 10:
                    # Branches: k selects flag and polarity.
                    pc += 2
                    if k == 0:
                        t = nz != 0 and nz != 0x100
                    elif k == 1:
                        t = nz == 0 or nz == 0x100
                    elif k == 2:
                        t = not nz & 0x180
                    elif k == 3:
                        t = nz & 0x180
                    elif k == 4:
                        t = not c
                    elif k == 5:
                        t = c
                    elif k == 6:
                        t = not p & 0x40
                    else:
                        t = p & 0x40
                    if t:
                        d = code[i + 1]
                        if d & 0x80:
                            n = pc + d - 256
                            cyc += 4 if (n ^ pc) & 0xFF00 else 3
                            if d >= 0xF4 and n >= base >= 0x8000 and type(code) is bytes:
                                key = (id(code), pc)
                                loop = idle.get(key)
                                if loop is None:
                                    loop = idle[key] = self._idle_loop(
                                        code, n - base, i)
                                if loop:
                                    lim = stop
                                    if loop < 0:
                                        loop = -loop
                                        lim = min(lim, ppu.status_change()) - 8
                                    loop += 4 if (n ^ pc) & 0xFF00 else 3
                                    if lim - cyc > loop:
                                        cyc += int((lim - cyc) // loop) * loop
                            pc = n & 0xFFFF
                        else:
                            n = pc + d
                            cyc += 4 if (n ^ pc) & 0xFF00 else 3
                            pc = n & 0xFFFF
                    else:
                        cyc += 2
                    continue
                elif m:
                    if m == 2:
                        ad = code[i + 1]
                        pc += 2
                    elif m == 5:
                        ad = code[i + 1] | (code[i + 2] << 8)
                        pc += 3
                    elif m == 6 or m == 7:
                        n = code[i + 1] | (code[i + 2] << 8)
                        pc += 3
                        ad = (n + (x if m == 6 else y)) & 0xFFFF
                        if (n ^ ad) & 0xFF00:
                            if k < 16:
                                cy += 1
                            d = 1
                        else:
                            d = k >= 16
                        if d and 0x2000 <= n < 0x4020:
                            self.cycles = cyc + cy - 5
                            self._dummy((n & 0xFF00) | (ad & 0xFF))
                    elif m == 3:
                        ad = (code[i + 1] + x) & 0xFF
                        pc += 2
                    elif m == 9:
                        d = code[i + 1]
                        n = ram[d] | (ram[(d + 1) & 0xFF] << 8)
                        pc += 2
                        ad = (n + y) & 0xFFFF
                        if (n ^ ad) & 0xFF00 and k < 16:
                            cy += 1
                        if 0x2000 <= n < 0x4020:
                            if k >= 16 or (n ^ ad) & 0xFF00:
                                self.cycles = cyc + cy - 5
                                self._dummy((n & 0xFF00) | (ad & 0xFF))
                    elif m == 4:
                        ad = (code[i + 1] + y) & 0xFF
                        pc += 2
                    else:
                        d = (code[i + 1] + x) & 0xFF
                        ad = ram[d] | (ram[(d + 1) & 0xFF] << 8)
                        pc += 2
                    # ---- stores -------------------------------------------------
                    if k >= 24:
                        v = a if k == 24 else x if k == 25 else y
                        if ad < 0x2000:
                            ram[ad & 0x7FF] = v
                            cyc += cy
                            continue
                        if wram_w is not None and 0x6000 <= ad < 0x8000:
                            wram_w[ad - 0x6000] = v
                            cyc += cy
                            continue
                        self.cycles = cyc + cy - 4
                        if ad >= 0x4000:
                            if mapper.needs_cpu_clock:
                                self._clock_mapper(mapper)
                            write(ad, v)
                            cyc += cy
                            break
                        write(ad, v)
                        cyc += cy
                        if self.pending_nmi or mapper.irq_pending:
                            break
                        continue
                    # ---- read-modify-write ----------------------------------------
                    if k >= 16:
                        if ad < 0x2000:
                            v = ram[ad & 0x7FF]
                        else:
                            self.cycles = cyc + cy - 6
                            v = read(ad)
                            if mapper.needs_cpu_clock:
                                self._clock_mapper(mapper)
                            self.cycles = cyc + cy - 5
                            write(ad, v)
                            self.cycles = cyc + cy - 4
                        if k == 16:
                            nz = v = (v + 1) & 0xFF
                        elif k == 17:
                            nz = v = (v - 1) & 0xFF
                        elif k == 18:
                            c = v >> 7
                            nz = v = (v << 1) & 0xFF
                        elif k == 19:
                            c = v & 1
                            nz = v = v >> 1
                        elif k == 20:
                            n = (v << 1) | c
                            c = v >> 7
                            nz = v = n & 0xFF
                        else:
                            n = (v >> 1) | (c << 7)
                            c = v & 1
                            nz = v = n
                        cyc += cy
                        if ad < 0x2000:
                            ram[ad & 0x7FF] = v
                            continue
                        write(ad, v)
                        break
                    # ---- operand fetch --------------------------------------------
                    if ad < 0x2000:
                        v = ram[ad & 0x7FF]
                    elif ad >= 0x8000:
                        v = pages[(ad >> 13) & 3][ad & 0x1FFF]
                    elif wram is not None and ad >= 0x6000:
                        v = wram[ad - 0x6000]
                    else:
                        self.cycles = cyc + cy - 4
                        if ad >= 0x4020 and mapper.needs_cpu_clock:
                            self._clock_mapper(mapper)
                        v = read(ad)
                elif k:
                    # ---- implied / control flow -------------------------------------
                    if k < 9:
                        if k == 1:              # JMP abs
                            n = code[i + 1] | (code[i + 2] << 8)
                            cyc += 3
                            if n == pc and stop - cyc > 3:
                                cyc += int((stop - cyc) // 3) * 3
                            pc = n
                            continue
                        if k == 2:              # JSR
                            n = pc + 2
                            ram[0x100 | sp] = (n >> 8) & 0xFF
                            sp = (sp - 1) & 0xFF
                            ram[0x100 | sp] = n & 0xFF
                            sp = (sp - 1) & 0xFF
                            pc = code[i + 1] | (code[i + 2] << 8)
                        elif k == 3:            # RTS
                            sp = (sp + 1) & 0xFF
                            n = ram[0x100 | sp]
                            sp = (sp + 1) & 0xFF
                            n |= ram[0x100 | sp] << 8
                            if 0x2000 <= n < 0x4020:
                                self.cycles = cyc + 2
                                self._dummy(n)
                            pc = (n + 1) & 0xFFFF
                        elif k == 4:            # PHA
                            ram[0x100 | sp] = a
                            sp = (sp - 1) & 0xFF
                            pc += 1
                        elif k == 5:            # PLA
                            sp = (sp + 1) & 0xFF
                            nz = a = ram[0x100 | sp]
                            pc += 1
                        elif k == 6:            # INX
                            nz = x = (x + 1) & 0xFF
                            pc += 1
                        elif k == 7:            # DEX
                            nz = x = (x - 1) & 0xFF
                            pc += 1
                        else:                   # INY
                            nz = y = (y + 1) & 0xFF
                            pc += 1
                    else:
                        pc += 1
                        if k == 9:
                            nz = y = (y - 1) & 0xFF
                        elif k == 10:
                            nz = x = a
                        elif k == 11:
                            nz = y = a
                        elif k == 12:
                            nz = a = x
                        elif k == 13:
                            nz = a = y
                        elif k == 14:
                            c = 0
                        elif k == 15:
                            c = 1
                        elif k == 16:
                            c = a >> 7
                            nz = a = (a << 1) & 0xFF
                        elif k == 17:
                            c = a & 1
                            nz = a = a >> 1
                        elif k == 18:
                            n = (a << 1) | c
                            c = a >> 7
                            nz = a = n & 0xFF
                        elif k == 19:
                            n = (a >> 1) | (c << 7)
                            c = a & 1
                            nz = a = n
                        elif k == 20:
                            nz = x = sp
                        elif k == 21:
                            sp = x
                        elif k == 22:
                            p &= 0xBF
                    cyc += cy
                    continue
                else:
                    # ---- everything else: complete table, one instruction ----------
                    self.a, self.x, self.y, self.sp = a, x, y, sp
                    self.pc = (pc + 1) & 0xFFFF
                    self.p = q = (p | c | (0x82 if nz == 0x100 else
                                           nz & 0x80 if nz else 0x02)) | 0x20
                    self.cycles = cyc + cy - 4
                    if mapper.needs_cpu_clock:
                        self._clock_mapper(mapper)
                    fn, cy = table[op]
                    cyc += cy + (fn() or 0)
                    a, x, y, sp, pc = self.a, self.x, self.y, self.sp, self.pc
                    p = self.p
                    c = p & 1
                    nz = 0 if p & 0x02 else ((p & 0x80) or 1)
                    if p & 0x82 == 0x82:
                        nz = 0x100
                    # CLI/SEI/PLP poll before their flag change takes effect.
                    self._irq_mask = (q if op in (0x58, 0x78, 0x28) else p) & 4
                    p &= 0x7C
                    if op in (0x58, 0x78, 0x28):
                        self._late_mask = True
                    if cyc < stop and op not in (0x58, 0x78, 0x28, 0x40, 0x00) \
                            and not self.jammed and not self.pending_nmi \
                            and not bus.dma_stall and not mapper.irq_pending \
                            and mapper is bus.mapper:
                        continue
                    break
                # ---- ALU / loads (v holds the operand) ----------------------------
                cyc += cy
                if k == 0:
                    nz = a = v
                elif k == 1:
                    nz = x = v
                elif k == 2:
                    nz = y = v
                elif k == 3:
                    n = a - v
                    c = 1 if n >= 0 else 0
                    nz = n & 0xFF
                elif k == 4:
                    nz = a = a & v
                elif k == 5:
                    nz = a = a | v
                elif k == 6:
                    nz = a = a ^ v
                elif k <= 8:
                    if k == 8:
                        v ^= 0xFF
                    n = a + v + c
                    if ~(a ^ v) & (a ^ n) & 0x80:
                        p |= 0x40
                    else:
                        p &= 0xBF
                    c = n >> 8
                    nz = a = n & 0xFF
                elif k == 9:
                    n = x - v
                    c = 1 if n >= 0 else 0
                    nz = n & 0xFF
                elif k == 10:
                    n = y - v
                    c = 1 if n >= 0 else 0
                    nz = n & 0xFF
                else:                           # BIT
                    p = (p & 0xBF) | (v & 0x40)
                    if a & v:
                        nz = (v & 0x80) or 1
                    else:
                        nz = 0x100 if v & 0x80 else 0
            self.a, self.x, self.y, self.sp, self.pc = a, x, y, sp, pc
            self.p = (p | c | (0x82 if nz == 0x100 else
                               nz & 0x80 if nz else 0x02)) | 0x20
            self.cycles = cyc
            if self._late_mask:
                self._late_mask = False
            else:
                self._irq_mask = p & 0x04
        if bus.mapper.needs_cpu_clock:
            self._clock_mapper(bus.mapper)
        return self.cycles - began

    def _clock_mapper(self, mapper):
        n = self.cycles - self._mapper_cycles
        if n > 0:
            self._mapper_cycles = self.cycles
            mapper.cpu_clock(n)


# =============================================================================
#  Engine — NES system (CPU / PPU / APU core, NTSC / PAL / Dendy)
# =============================================================================

class NES:
    def __init__(self, rom_path, audio=None, region="auto", pal60=False,
                 console="auto"):
        self.rom = ROM(rom_path)
        self.mapper_supported = self.rom.header.mapper in _MAPPER_TABLE
        self.timing = NTSC_TIMING
        self.pal60 = pal60
        self.mapper = make_mapper(self.rom)
        self.ppu = PPU(self.mapper, self.timing)
        self.apu = APU(self.timing)
        self.pad1 = Controller()
        self.pad2 = Controller()
        self.bus = Bus(self.mapper, self.ppu, self.apu, self.pad1, self.pad2)
        self.apu.bus = self.bus
        self.apu.dmc.bus = self.bus
        self.apu.audio = audio
        self.apu.now = 0
        if self.mapper.has_audio:
            self.apu.exp_audio = self.mapper
        self.ppu.apu = self.apu
        self.cpu = CPU(self.bus)
        self.mapper.cpu = self.cpu
        self.ppu.cpu = self.cpu
        self.apu.cpu = self.cpu
        self.save_path = _side_path(rom_path, ".sav")
        self._saved = b""
        self.frame_sec = 1.0 / DEFAULT_FPS
        self.set_region(region)
        self.set_console(console)
        self._load_battery()
        self.boot_pc = self.cpu.reset(power=True)
        self.ppu.scanline = 0
        self.apu.now = self.cpu.cycles
        # Power-on acts as if $4017 = $00 was written 9-12 cycles earlier.
        self.apu.frame_counter = 9
        self._cpu_target = float(self.cpu.cycles)

    # -- region ------------------------------------------------------------------
    def set_region(self, region):
        if region == "auto":
            region = self.rom.header.tv_system.lower()
        if region not in TIMINGS:
            region = "ntsc"
        self.region = region
        self.timing = TIMINGS[region]
        self.ppu.timing = self.timing
        self.apu.set_timing(self.timing)
        self._pace()

    def _pace(self):
        """Frame length, and the sample rate that keeps the sound in step."""
        fps = DEFAULT_FPS if self.pal60 else self.timing.fps
        self.frame_sec = 1.0 / fps
        self.apu.cycles_per_sample = (self.timing.cpu_hz * fps / self.timing.fps
                                      / SAMPLE_RATE)

    def set_console(self, console):
        """'nes' (NES-001 / PAL NES), 'famicom' (HVC-001) or 'auto'.

        Auto picks Famicom for FDS images and Dendy timing, NES otherwise."""
        if console not in ("nes", "famicom"):
            console = ("famicom" if (self.rom.fds is not None
                                     or self.region == "dendy") else "nes")
        self.console = console
        self.bus.set_console(console)

    def reset(self):
        """Reset button: CPU/PPU/APU reset sequence, RAM and mapper kept."""
        self.ppu.reset()
        self.apu.reset()
        self.mapper.button_reset()
        self.boot_pc = self.cpu.reset(power=False)
        self._cpu_target = float(self.cpu.cycles)
        self.ppu.scanline = 0
        return self.boot_pc

    def set_pal60(self, on):
        self.pal60 = bool(on)
        self._pace()

    # -- battery-backed PRG-RAM (.sav next to the ROM) ---------------------------
    def _load_battery(self):
        if not self.rom.header.battery or not os.path.isfile(self.save_path):
            return
        try:
            with open(self.save_path, "rb") as f:
                data = f.read()
        except OSError:
            return
        self.mapper.load_battery(data)
        self._saved = bytes(self.mapper.battery_data())

    def save_battery(self):
        if not self.rom.header.battery:
            return False
        data = bytes(self.mapper.battery_data())
        if data == self._saved:
            return False
        try:
            # Write beside the old file first so a crash cannot eat the save.
            tmp = self.save_path + ".tmp"
            with open(tmp, "wb") as f:
                f.write(data)
            os.replace(tmp, self.save_path)
        except OSError:
            return False
        self._saved = data
        return True

    def run_frame(self):
        cpu = self.cpu
        ppu = self.ppu
        run = cpu.run
        timing = self.timing
        line_cycles = timing.cycles_per_scanline
        hblank_at = 256.0 / timing.ppu_per_cpu
        dot = 1.0 / timing.ppu_per_cpu
        t = self._cpu_target
        pre = timing.scanlines - 1
        for line in range(timing.scanlines):
            start = t
            end = start + line_cycles
            if (line == pre and ppu.odd_frame and (ppu.mask & 0x18)
                    and timing.odd_skip):
                end -= 1.0 / timing.ppu_per_cpu
            ppu.begin_line(line, start)
            nxt = line + 1
            if nxt == timing.vblank_line:
                ppu._vbl_at = end + dot
            elif nxt == pre:
                ppu._vbl_clr_at = end + dot
            mid = start + hblank_at
            # Keep mapper/PPU event ordering, but avoid a redundant CPU call
            # when an instruction or DMA already crossed the boundary.
            if cpu.cycles < mid:
                run(mid)
            ppu.end_line(line)
            if cpu.cycles < end:
                run(end)
            t = end
        self.apu.run_to(cpu.cycles)
        self._cpu_target = t


# =============================================================================
#  Save states
# =============================================================================

_SKIP_MAPPER_KEYS = frozenset((
    "rom", "header", "prg", "chr", "ciram", "nt", "_ci", "cpu", "exram",
    "_exram_page", "chr_srcs", "chr_ram", "slot_buf", "slot_off", "slots",
    "prg_ram", "prg_pages", "prg_banks8", "chr_vers", "chr_ci",
    "offs4", "bios",
))

_SKIP_PPU_KEYS = frozenset(("mapper", "cpu", "apu", "framebuffer", "_bg_key",
                            "_fetch_hook", "timing", "_bg_xlat",
                            "_half_cache", "_spr_lines"))


def capture_state(nes):
    m = nes.mapper
    mstate = {k: copy.deepcopy(v) for k, v in m.__dict__.items()
              if k not in _SKIP_MAPPER_KEYS}
    pstate = {k: copy.deepcopy(v) for k, v in nes.ppu.__dict__.items()
              if k not in _SKIP_PPU_KEYS}
    dmc_bus, nes.apu.dmc.bus = nes.apu.dmc.bus, None
    try:
        astate = {k: copy.deepcopy(v) for k, v in nes.apu.__dict__.items()
                  if k not in ("bus", "cpu", "audio", "exp_audio", "timing")}
    finally:
        nes.apu.dmc.bus = dmc_bus
    cstate = {k: v for k, v in nes.cpu.__dict__.items()
              if k not in ("bus", "_mapper", "_table", "_idle_cache")}
    return {
        "mapper": mstate,
        "mapper_class": type(m).__name__,
        "ppu": pstate,
        "apu": astate,
        "cpu": cstate,
        "ram": bytes(nes.bus.ram),
        "prg_ram": bytes(m.prg_ram),
        "chr": bytes(m.chr),
        "ciram": bytes(m.ciram),
        "chr_ram": bytes(getattr(m, "chr_ram", b"")),
        "exram": bytes(getattr(m, "exram", b"")),
        "cpu_target": nes._cpu_target,
        "pads": (nes.pad1.state, nes.pad2.state,
                 nes.bus.pad3.state, nes.bus.pad4.state),
        "region": nes.region,
        "pal60": nes.pal60,
        "console": nes.console,
    }


def restore_state(nes, st):
    if st.get("region"):
        nes.set_region(st["region"])
        nes.set_pal60(st.get("pal60", False))
    if st.get("console"):
        nes.set_console(st["console"])
    m = make_mapper(nes.rom)
    m.__dict__.update(st["mapper"])
    m.cpu = nes.cpu
    m.prg_ram[:len(st["prg_ram"])] = st["prg_ram"]
    m.chr[:len(st["chr"])] = st["chr"]
    m.ciram[:] = st["ciram"]
    if st.get("chr_ram") and hasattr(m, "chr_ram"):
        n = min(len(m.chr_ram), len(st["chr_ram"]))
        m.chr_ram[:n] = st["chr_ram"][:n]
    if st.get("exram") and hasattr(m, "exram"):
        n = min(len(m.exram), len(st["exram"]))
        m.exram[:n] = st["exram"][:n]
    for i in range(4):
        m.prg_pages[i] = m.prg_banks8[(m.prg_map[i] >> 13) % m.prg_count8]
    if hasattr(m, "_update_nt"):
        m._update_nt()
    elif getattr(m, "four_screen", False):
        m.nt = list(m._ci)
    else:
        m.mirroring = m._mirroring
    for meth in ("_update_prg", "_update_chr", "_update_fill"):
        fn = getattr(m, meth, None)
        if fn is not None:
            fn()
    if hasattr(m, "set_fetch") and getattr(m, "split_chr", False):
        m.set_fetch(getattr(m, "fetch", 2), getattr(m, "large", False))
    m.cpu = nes.cpu

    nes.mapper = m
    nes.bus.mapper = m
    nes.cpu._mapper = m
    nes.ppu.mapper = m
    nes.ppu._fetch_hook = m.set_fetch if m.split_chr else None
    if m.has_audio:
        nes.apu.exp_audio = m
    nes.bus.ram[:] = st["ram"]
    nes.ppu.__dict__.update(st["ppu"])
    nes.ppu.mapper = m
    nes.ppu.cpu = nes.cpu
    nes.ppu.apu = nes.apu
    nes.ppu._bg_key = None
    nes.ppu._half_cache = {}
    nes.ppu._spr_dirty = nes.ppu._ovf_dirty = True
    nes.ppu.timing = nes.timing
    nes.apu.__dict__.update(st["apu"])
    nes.apu.bus = nes.bus
    nes.apu.cpu = nes.cpu
    nes.apu.dmc.bus = nes.bus
    nes.apu.exp_audio = m if m.has_audio else None
    nes.apu.timing = nes.timing
    nes._pace()
    nes.bus.vs_mapper = m if hasattr(m, "strobe_write") else None
    nes.cpu.__dict__.update(st["cpu"])
    nes.cpu.bus = nes.bus
    p1, p2, p3, p4 = st["pads"]
    nes.pad1.state, nes.pad2.state = p1, p2
    nes.bus.pad3.state, nes.bus.pad4.state = p3, p4
    nes._cpu_target = st["cpu_target"]


# =============================================================================
#  Tkinter GUI — luiginesemu0.11.x (File/CPU/Options/Help, viewport, status)
# =============================================================================

SCALE = 2
SCREEN_W = 256
SCREEN_H = 240
APP_NAME = "luiginesemu"
APP_VERSION = "0.11.x"
APP_BUILD = "0.11.x"
WINDOW_TITLE = f"{APP_NAME}{APP_VERSION}"
_PPM_HEADER = b"P6\n256 240\n255\n"

KEYMAP_P1 = {
    "x": Controller.BTN_A,
    "X": Controller.BTN_A,
    "z": Controller.BTN_B,
    "Z": Controller.BTN_B,
    "Return": Controller.BTN_START,
    "Shift_R": Controller.BTN_SELECT,
    "Shift_L": Controller.BTN_SELECT,
    "Up": Controller.BTN_UP,
    "Down": Controller.BTN_DOWN,
    "Left": Controller.BTN_LEFT,
    "Right": Controller.BTN_RIGHT,
    "w": Controller.BTN_UP, "W": Controller.BTN_UP,
    "s": Controller.BTN_DOWN, "S": Controller.BTN_DOWN,
    "a": Controller.BTN_LEFT, "A": Controller.BTN_LEFT,
    "d": Controller.BTN_RIGHT, "D": Controller.BTN_RIGHT,
}

# Player 2 on IJKL.
KEYMAP_P2 = {
    "i": Controller.BTN_UP, "I": Controller.BTN_UP,
    "k": Controller.BTN_DOWN, "K": Controller.BTN_DOWN,
    "j": Controller.BTN_LEFT, "J": Controller.BTN_LEFT,
    "l": Controller.BTN_RIGHT, "L": Controller.BTN_RIGHT,
    "m": Controller.BTN_A, "M": Controller.BTN_A,
    "n": Controller.BTN_B, "N": Controller.BTN_B,
    "comma": Controller.BTN_START,
    "period": Controller.BTN_SELECT,
}


def _host_setup():
    """Per-OS process setup; must run before the first window exists."""
    if sys.platform != "win32":
        return
    try:
        # Tk timers follow the system tick, 15.6 ms by default: too coarse
        # for 60 fps.
        ctypes.windll.winmm.timeBeginPeriod(1)
    except (AttributeError, OSError):
        pass
    try:
        ctypes.windll.shcore.SetProcessDpiAwareness(1)
    except (AttributeError, OSError):
        try:
            ctypes.windll.user32.SetProcessDPIAware()
        except (AttributeError, OSError):
            pass
    try:
        # Own taskbar button and icon instead of python.exe's.
        ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID(
            "ackondo.luiginesemu.0.11.x")
    except (AttributeError, OSError):
        pass


def _missing_tk_hint():
    if sys.platform == "darwin":
        how = "brew install python-tk   (or use the python.org installer)"
    elif sys.platform == "win32":
        how = 'rerun the Python installer, "Modify", and tick "tcl/tk and IDLE"'
    elif sys.platform.startswith("linux"):
        how = ("sudo apt install python3-tk   |   sudo dnf install python3-tkinter"
               "   |   sudo pacman -S tk")
    else:
        how = "install the tkinter package for this Python version"
    return f"{WINDOW_TITLE} needs tkinter for its window: {how}"


class EmuApp:
    # MarioNES 1.5 layout: menu strip, black viewport flush to the frame, and
    # a flat status bar holding only the right-aligned fps counter at rest.
    BG = "#f0f0f0"
    VIEWPORT_BG = "#000000"
    STATUS_BG = "#f0f0f0"
    STATUS_FG = "#6d6d6d"
    STATUS_LINE = "#d7d7d7"
    MENU_BG = "#f5f6f7"
    MENU_FG = "#000000"
    MENU_HI = "#cce4f7"
    STATUS_MS = 4000
    # Status text containing any of these stays up; the rest fades.
    STATUS_STICKY = ("error", "failed", "unsupported", "fell back",
                     "odd reset", "[paused]")

    def __init__(self, root, rom_path=None, scale=0, region="auto",
                 console="auto", pal60=False):
        self.root = root
        self.root.title(WINDOW_TITLE)
        self.root.configure(bg=self.BG)
        self.nes = None
        self.running = False
        self.paused = False
        self.audio = None
        self.windowing = root.tk.call("tk", "windowingsystem")
        if not scale:
            # High-DPI Windows desktops: keep the picture a readable size.
            dpi = root.winfo_fpixels("1i") if self.windowing == "win32" else 96
            scale = int(SCALE * dpi / 96.0 + 0.25)
        self.scale = max(1, min(4, scale))
        self.region_override = region
        self.console_override = console
        self.pal60 = pal60
        self._releases = {}
        self.frame_skip = 0
        self.turbo = False
        self.four_score = False
        self.fps = 0.0
        self._fps_frames = 0
        self._fps_t0 = time.perf_counter()
        self._frame_clock = time.perf_counter() + 1.0 / DEFAULT_FPS
        self._autosave_frames = 0
        self._ppm = None
        self._frame_img = None
        self._state_slot = 1
        self._build_menu()
        self._build_widgets()
        self._bind_keys()
        self._set_icon()
        self._fit_window()
        if AUDIO_ENABLED:
            try:
                self.audio = AudioStream()
                self.audio.start()
            except Exception:
                self.audio = None
        self.root.protocol("WM_DELETE_WINDOW", self._quit)
        if self.windowing == "aqua":
            for name, fn in (("::tk::mac::Quit", self._quit),
                             ("tkAboutDialog", self._about),
                             ("::tk::mac::OpenDocument",
                              lambda *paths: paths and self._open(paths[0]))):
                try:
                    self.root.createcommand(name, fn)
                except tk.TclError:
                    pass
        if rom_path and os.path.isfile(rom_path):
            self._open(rom_path)
        else:
            self._show_splash()
        self._schedule_frame()

    def _fit_window(self):
        """Frame hugs the viewport: no border strip around the picture."""
        self.root.update_idletasks()
        self.root.minsize(SCREEN_W * self.scale,
                          SCREEN_H * self.scale + self.status_frame.winfo_reqheight())

    def _set_icon(self):
        """Small green cartridge for the title bar."""
        icon = tk.PhotoImage(width=32, height=32)
        for color, box in (("#0b5a1e", (4, 3, 28, 29)),
                           ("#2fa84a", (6, 5, 26, 27)),
                           ("#f4f4f4", (9, 9, 23, 19)),
                           ("#0b5a1e", (12, 10, 14, 18)),
                           ("#0b5a1e", (12, 16, 20, 18)),
                           ("#0b5a1e", (9, 22, 23, 24))):
            icon.put(color, to=box)
        self._icon = icon
        try:
            self.root.iconphoto(True, icon)
        except tk.TclError:
            pass

    def _status_changed(self, *_args):
        if self._status_job is not None:
            self.root.after_cancel(self._status_job)
            self._status_job = None
        text = self.status_var.get()
        if text and not any(k in text for k in self.STATUS_STICKY):
            self._status_job = self.root.after(self.STATUS_MS, self._status_clear)

    def _status_clear(self):
        self._status_job = None
        self.status_var.set("")

    def _build_menu(self):
        self.root.option_add("*Menu.background", self.MENU_BG)
        self.root.option_add("*Menu.foreground", self.MENU_FG)
        self.root.option_add("*Menu.activeBackground", self.MENU_HI)
        self.root.option_add("*Menu.activeForeground", self.MENU_FG)
        menubar = tk.Menu(self.root, bd=0, relief="flat", activeborderwidth=1)
        mod = "Cmd+" if self.windowing == "aqua" else "Ctrl+"

        m_file = tk.Menu(menubar, tearoff=0)
        m_file.add_command(label="Open ROM...", command=self._open_dialog,
                           accelerator=mod + "O")
        m_file.add_command(label="Close ROM", command=self._close_rom)
        m_file.add_separator()
        m_file.add_command(label="Exit", command=self._quit,
                           accelerator={"aqua": "Cmd+Q", "win32": "Alt+F4"}.get(
                               self.windowing, "Ctrl+Q"))
        menubar.add_cascade(label="File", menu=m_file)

        m_cpu = tk.Menu(menubar, tearoff=0)
        m_cpu.add_command(label="Reset", command=self._reset, accelerator=mod + "R")
        m_cpu.add_command(label="Power Cycle", command=self._power_cycle)
        m_cpu.add_separator()
        m_cpu.add_command(label="Pause", command=self._toggle_pause, accelerator="P")
        m_cpu.add_separator()
        m_cpu.add_command(label="Save State", command=self._state_save,
                          accelerator="F5")
        m_cpu.add_command(label="Load State", command=self._state_load,
                          accelerator="F8")
        slots = tk.Menu(m_cpu, tearoff=0)
        for i in range(1, 6):
            slots.add_command(label=f"Slot {i}",
                              command=lambda n=i: self._select_slot(n))
        m_cpu.add_cascade(label="State Slot", menu=slots)
        m_cpu.add_separator()
        m_cpu.add_command(label="FDS: Flip / Next Disk Side",
                          command=self._disk_flip, accelerator="F9")
        menubar.add_cascade(label="CPU", menu=m_cpu)

        m_opt = tk.Menu(menubar, tearoff=0)
        zoom = tk.Menu(m_opt, tearoff=0)
        for s in (1, 2, 3, 4):
            zoom.add_command(label=f"{s}x", command=lambda n=s: self._set_zoom(n))
        m_opt.add_cascade(label="Zoom", menu=zoom)
        region = tk.Menu(m_opt, tearoff=0)
        for key, label in (("auto", "Auto (header)"), ("ntsc", "NTSC 60 Hz"),
                           ("pal", "PAL 50 Hz"), ("dendy", "Dendy 50 Hz")):
            region.add_command(label=label,
                               command=lambda k=key: self._set_region(k))
        m_opt.add_cascade(label="Region", menu=region)
        console = tk.Menu(m_opt, tearoff=0)
        for key, label in (("auto", "Auto (FDS/Dendy -> Famicom)"),
                           ("nes", "NES (NES-001 / PAL NES)"),
                           ("famicom", "Famicom (HVC-001, mic)")):
            console.add_command(label=label,
                                command=lambda k=key: self._set_console(k))
        m_opt.add_cascade(label="Console", menu=console)
        self._pal60_var = tk.BooleanVar(value=self.pal60)
        m_opt.add_checkbutton(label="PAL 60 Hz speed-up",
                              variable=self._pal60_var,
                              command=self._toggle_pal60)
        m_opt.add_separator()
        self._sound_var = tk.BooleanVar(value=AUDIO_ENABLED)
        m_opt.add_checkbutton(label="Sound", variable=self._sound_var,
                              command=self._toggle_sound)
        fs = tk.Menu(m_opt, tearoff=0)
        for n in (0, 1, 2, 3):
            fs.add_command(label="Off" if n == 0 else f"Skip {n}",
                           command=lambda k=n: self._set_frame_skip(k))
        m_opt.add_cascade(label="Frame skip", menu=fs)
        m_opt.add_separator()
        self._fs_var = tk.BooleanVar(value=False)
        m_opt.add_checkbutton(label="4 players (Four Score / FC adapter)",
                              variable=self._fs_var,
                              command=self._toggle_four_score)
        m_opt.add_command(label=f"Speed... locked {DEFAULT_FPS:.0f} FPS",
                          state="disabled")
        menubar.add_cascade(label="Options", menu=m_opt)

        m_help = tk.Menu(menubar, tearoff=0)
        m_help.add_command(label="Controls", command=self._controls_help)
        m_help.add_separator()
        m_help.add_command(label=f"About {APP_NAME}", command=self._about)
        menubar.add_cascade(label="Help", menu=m_help)

        self.root.config(menu=menubar)

    def _build_widgets(self):
        # Status bar first so the viewport fills remaining space above it.
        status_frame = tk.Frame(self.root, bg=self.STATUS_BG, bd=0)
        status_frame.pack(side="bottom", fill="x")
        self.status_frame = status_frame
        tk.Frame(status_frame, bg=self.STATUS_LINE, height=1).pack(
            side="top", fill="x")
        self._status_job = None
        self.status_var = tk.StringVar(value="")
        self.status_var.trace_add("write", self._status_changed)
        self.status_fps_var = tk.StringVar(value="--- fps")
        tk.Label(status_frame, textvariable=self.status_fps_var, anchor="e",
                 bg=self.STATUS_BG, fg=self.STATUS_FG, bd=0,
                 font=("TkDefaultFont", 9)).pack(side="right", padx=(4, 14), pady=2)
        # width=1 keeps long messages from stretching the window.
        tk.Label(status_frame, textvariable=self.status_var, anchor="w", width=1,
                 bg=self.STATUS_BG, fg=self.STATUS_FG, bd=0,
                 font=("TkDefaultFont", 9)).pack(
                     side="left", fill="x", expand=True, padx=(6, 0), pady=2)

        cw = SCREEN_W * self.scale
        ch = SCREEN_H * self.scale
        self.canvas = tk.Canvas(self.root, width=cw, height=ch,
                                bg=self.VIEWPORT_BG, highlightthickness=0, bd=0)
        self.canvas.pack(side="top", fill="both", expand=True)
        self.photo = tk.PhotoImage(width=cw, height=ch)
        self.canvas_img = self.canvas.create_image(0, 0, image=self.photo,
                                                   anchor="nw")

    def _bind_keys(self):
        self.root.bind("<KeyPress>",   self._on_key_down)
        self.root.bind("<KeyRelease>", self._on_key_up)
        self.root.bind("<Control-o>",  lambda e: self._open_dialog())
        self.root.bind("<Control-O>",  lambda e: self._open_dialog())
        self.root.bind("<Control-r>",  lambda e: self._reset())
        self.root.bind("<Control-R>",  lambda e: self._reset())
        self.root.bind("<KeyPress-p>", lambda e: self._toggle_pause())
        self.root.bind("<KeyPress-P>", lambda e: self._toggle_pause())
        self.root.bind("<Pause>",      lambda e: self._toggle_pause())
        self.root.bind("<F5>",         lambda e: self._state_save())
        self.root.bind("<F8>",         lambda e: self._state_load())
        self.root.bind("<F9>",         lambda e: self._disk_flip())
        self.root.bind("<FocusOut>",   self._on_focus_out)
        if self.windowing == "aqua":
            self.root.bind("<Command-o>", lambda e: self._open_dialog())
            self.root.bind("<Command-r>", lambda e: self._reset())
        elif self.windowing == "x11":
            self.root.bind("<Control-q>", lambda e: self._quit())

    def _on_focus_out(self, ev):
        """No key-up arrives once another window has the focus."""
        if ev.widget is self.root:
            self.turbo = False
            if self.nes is not None:
                self.nes.pad1.state = self.nes.pad2.state = 0
                self.nes.bus.mic = False

    def _on_key_down(self, ev):
        job = self._releases.pop(ev.keysym.lower(), None)
        if job is not None:
            self.root.after_cancel(job)     # X11 auto-repeat, still held
            return
        if ev.keysym == "Tab" and not self.turbo:
            self.turbo = True
            return
        if self.nes is None:
            return
        if ev.keysym in ("q", "Q"):
            self.nes.bus.mic = True
            return
        bit = KEYMAP_P1.get(ev.keysym)
        if bit is not None:
            self.nes.pad1.state |= bit
            return
        bit = KEYMAP_P2.get(ev.keysym)
        if bit is not None:
            self.nes.pad2.state |= bit

    def _on_key_up(self, ev):
        if self.windowing == "x11":
            # X11 repeats a held key as release/press pairs.  Believe the
            # release only if no press follows it at once.
            key = ev.keysym.lower()
            old = self._releases.pop(key, None)
            if old is not None:
                self.root.after_cancel(old)
            self._releases[key] = self.root.after(
                12, lambda: (self._releases.pop(key, None), self._key_released(ev)))
        else:
            self._key_released(ev)

    def _key_released(self, ev):
        if ev.keysym == "Tab":
            self.turbo = False
            return
        if self.nes is None:
            return
        if ev.keysym in ("q", "Q"):
            self.nes.bus.mic = False
            return
        bit = KEYMAP_P1.get(ev.keysym)
        if bit is not None:
            self.nes.pad1.state &= ~bit & 0xFF
            return
        bit = KEYMAP_P2.get(ev.keysym)
        if bit is not None:
            self.nes.pad2.state &= ~bit & 0xFF

    def _show_splash(self):
        cw = SCREEN_W * self.scale
        ch = SCREEN_H * self.scale
        self.photo = tk.PhotoImage(width=cw, height=ch)
        self.photo.put("#000000", to=(0, 0, cw, ch))
        self._frame_img = None
        self.canvas.itemconfig(self.canvas_img, image=self.photo)
        self.canvas.delete("splash")
        self.canvas.create_text(cw // 2, ch // 2 - 12, anchor="center",
                                text=WINDOW_TITLE, fill="#c0c0c0",
                                font=("TkDefaultFont", 16, "bold"), tags="splash")
        self.canvas.create_text(cw // 2, ch // 2 + 14, anchor="center",
                                text="File > Open ROM... to begin",
                                fill="#808080", font=("TkDefaultFont", 10),
                                tags="splash")

    def _hide_splash(self):
        self.canvas.delete("splash")

    def _rom_display_name(self, path):
        name = os.path.splitext(os.path.basename(path))[0]
        return name.replace("_", " ").replace(".", " ")

    def _open_dialog(self):
        path = filedialog.askopenfilename(
            title="Open NES / FDS image",
            filetypes=[("NES / FDS ROM", ("*.nes", "*.NES", "*.fds", "*.FDS",
                                          "*.zip", "*.ZIP")),
                       ("All files", "*")])
        if path:
            self._open(path)

    def _open(self, path):
        self._close_rom()
        if self.audio is not None:
            self.audio.start()
        try:
            nes = NES(path, self.audio, self.region_override, self.pal60,
                      self.console_override)
        except Exception as e:
            messagebox.showerror(APP_NAME,
                                 f"Failed to load ROM:\n{path}\n\n{e}")
            self._show_splash()
            return
        self.nes = nes
        self.running = True
        self.paused = False
        self._ppm = None
        self._fps_frames = 0
        self._fps_t0 = time.perf_counter()
        self._frame_clock = time.perf_counter() + nes.frame_sec
        self._hide_splash()
        nes.bus.set_four_score(self.four_score)
        h = nes.rom.header
        notes = []
        if not nes.mapper_supported:
            notes.append(f"mapper {h.mapper} unsupported")
        if nes.mapper.fallback_from:
            notes.append(f"{nes.mapper.fallback_from} fell back to NROM")
        if nes.boot_pc < 0x8000:
            notes.append(f"odd reset vector ${nes.boot_pc:04X}")
        note = ("  [" + ", ".join(notes) + "]") if notes else ""
        self.status_var.set(f"{self._rom_display_name(path)} booted  "
                            f"[mapper {h.mapper}, {nes.console} {nes.region} "
                            f"{nes.timing.fps:.2f} Hz, reset ${nes.boot_pc:04X}]"
                            + note)
        self.status_fps_var.set("--- fps")
        self.root.title(WINDOW_TITLE)

    def _disk_flip(self):
        disk = getattr(self.nes.mapper, "insert", None) if self.nes else None
        if disk is None:
            return
        m = self.nes.mapper
        disk(m.side + 1)
        self.status_var.set(f"disk {m.side // 2 + 1} side {'AB'[m.side & 1]}")

    def _save_battery(self):
        if self.nes is not None:
            self.nes.save_battery()

    def _close_rom(self):
        self._save_battery()
        if self.nes is not None:
            self.nes.apu.audio = None
            self.nes.ppu.apu = None
            self.nes.ppu.cpu = None
            self.nes.mapper.cpu = None
            self.nes = None
        if self.audio is not None:
            self.audio.stop()
        self.running = False
        self.paused = False
        self.status_var.set("No ROM loaded.")
        self.status_fps_var.set("--- fps")
        self.root.title(WINDOW_TITLE)
        self._show_splash()

    def _reset(self):
        if self.nes:
            self.nes.reset()
            if self.audio and self.nes.apu:
                self.nes.apu.audio = self.audio

    def _power_cycle(self):
        if self.nes:
            path = self.nes.rom.header.filename
            self._save_battery()
            self._open(path)

    def _toggle_pause(self):
        if not self.nes:
            return
        self.paused = not self.paused
        s = self.status_var.get().replace("  [paused]", "")
        if self.paused:
            s += "  [paused]"
        self.status_var.set(s)

    def _set_zoom(self, n):
        self.scale = max(1, min(4, n))
        cw = SCREEN_W * self.scale
        ch = SCREEN_H * self.scale
        self.canvas.configure(width=cw, height=ch)
        self._fit_window()
        self.photo = tk.PhotoImage(width=cw, height=ch)
        self.canvas.itemconfig(self.canvas_img, image=self.photo)
        self._frame_img = None
        if self.nes is None:
            self._show_splash()
        else:
            self._blit()

    def _set_region(self, key):
        self.region_override = key
        if self.nes is not None:
            path = self.nes.rom.header.filename
            self._save_battery()
            self._open(path)

    def _set_console(self, key):
        self.console_override = key
        if self.nes is not None:
            self.nes.set_console(key)
            s = self.status_var.get()
            for old in ("nes ", "famicom "):
                s = s.replace(", " + old, ", " + self.nes.console + " ", 1)
            self.status_var.set(s)

    def _toggle_pal60(self):
        self.pal60 = bool(self._pal60_var.get())
        if self.nes is not None:
            self.nes.set_pal60(self.pal60)

    def _toggle_sound(self):
        global AUDIO_ENABLED
        on = bool(self._sound_var.get())
        AUDIO_ENABLED = on
        if on:
            if self.audio is None:
                try:
                    self.audio = AudioStream()
                except Exception:
                    self.audio = None
            if self.audio is not None:
                self.audio.start()
                if self.nes is not None:
                    self.nes.apu.audio = self.audio
        else:
            if self.nes is not None:
                self.nes.apu.audio = None
            if self.audio is not None:
                self.audio.stop()

    def _set_frame_skip(self, n):
        self.frame_skip = n

    def _toggle_four_score(self):
        self.four_score = bool(self._fs_var.get())
        if self.nes is not None:
            self.nes.bus.set_four_score(self.four_score)

    def _select_slot(self, n):
        self._state_slot = n
        self.status_var.set(self.status_var.get().split("  [state")[0]
                            + f"  [state slot {n}]")

    def _state_path(self):
        return _side_path(self.nes.rom.header.filename, f".st{self._state_slot}")

    def _state_save(self):
        if not self.nes:
            return
        try:
            with open(self._state_path(), "wb") as f:
                pickle.dump(capture_state(self.nes), f, protocol=4)
            self.status_var.set(self.status_var.get().split("  [state")[0]
                                + f"  [state saved {self._state_slot}]")
        except Exception as e:
            self.status_var.set(f"state save failed: {e}")

    def _state_load(self):
        if not self.nes:
            return
        path = self._state_path()
        if not os.path.isfile(path):
            self.status_var.set(f"state slot {self._state_slot} is empty")
            return
        try:
            with open(path, "rb") as f:
                st = pickle.load(f)
            restore_state(self.nes, st)
            self._frame_clock = time.perf_counter() + self.nes.frame_sec
            self.status_var.set(self.status_var.get().split("  [state")[0]
                                + f"  [state loaded {self._state_slot}]")
        except Exception as e:
            self.status_var.set(f"state load failed: {e}")

    def _about(self):
        messagebox.showinfo(
            f"About {APP_NAME}",
            f"{WINDOW_TITLE} (build {APP_BUILD})\n"
            f"Single-file NES/Famicom emulator, Python {sys.version.split()[0]}\n\n"
            "Menus: File, CPU, Options, Help.\n"
            f"Display locked at {DEFAULT_FPS:.0f} FPS (NTSC).\n"
            "PPU: 256x240, NTSC/PAL/Dendy timing (3.0/3.2 dot ratio, Dendy\n"
            "     vblank at line 291, PAL/Dendy emphasis swap), sprite 0.\n"
            "Consoles: NES-001, PAL NES, Famicom (mic, 4P adapter), Dendy.\n"
            "APU: cycle-driven 2A03 + VRC6 / MMC5 / FDS / 5B expansion audio.\n"
            "CPU: all 256 2A03 opcodes (official + unofficial).\n"
            "Mappers: " + ", ".join(str(m) for m in sorted(_MAPPER_TABLE)) + "."
            "\nFDS needs disksys.rom next to the disk image."
            "\nBattery saves: <rom>.sav next to the ROM.\n"
            "[c] ac kondo 1999-2026\n\n"
            "Headless boot check: luiginesemu.py rom.nes --headless --frames 60")

    def _controls_help(self):
        messagebox.showinfo(
            "Controls",
            "D-Pad  : Arrow keys (or WASD)\n"
            "A      : X\n"
            "B      : Z\n"
            "Start  : Enter\n"
            "Select : Shift\n\n"
            "Player 2: IJKL / N M / , .\n"
            "FC mic : hold Q (Famicom console mode)\n\n"
            "Pause  : P  (or Pause key)\n"
            "Turbo  : hold Tab\n"
            "Reset  : Ctrl+R (Cmd+R on macOS)\n"
            "Open   : Ctrl+O (Cmd+O on macOS)\n"
            "Save   : F5\n"
            "Load   : F8\n"
            "Disk   : F9 flips the FDS side")

    def _quit(self):
        self._save_battery()
        self.running = False
        if self.audio:
            self.audio.stop()
        if sys.platform == "win32":
            try:
                ctypes.windll.winmm.timeEndPeriod(1)
            except (AttributeError, OSError):
                pass
        try:
            self.root.destroy()
        except tk.TclError:
            pass

    def _schedule_frame(self):
        self.root.after(1, self._frame_tick)

    def _update_fps(self, frames=1):
        self._fps_frames += frames
        dt = time.perf_counter() - self._fps_t0
        if dt >= 1.0:
            self.fps = self._fps_frames / dt
            self._fps_frames = 0
            self._fps_t0 = time.perf_counter()
            self.status_fps_var.set(f"{self.fps:.0f} fps")

    def _frame_tick(self):
        now = time.perf_counter()
        if not (self.nes and self.running and not self.paused):
            frame_sec = self.nes.frame_sec if self.nes else 1.0 / DEFAULT_FPS
            self._frame_clock = now + frame_sec
            self._reschedule(max(1, math.ceil(frame_sec * 1000)))
            return
        frame_sec = self.nes.frame_sec
        if self.turbo:
            self._frame_clock = now
        if now < self._frame_clock:
            delay = self._frame_clock - now
            self._reschedule(max(1, math.ceil(delay * 1000)))
            return

        frames = 0
        budget = 8 if self.turbo else 2
        try:
            # Catch up a couple of hidden frames after a small OS/UI scheduling
            # hiccup, then blit once.  This keeps CPU/APU time at 60 Hz without
            # letting a delayed Tk callback create an ever-growing backlog.
            while frames < budget and now >= self._frame_clock:
                self.nes.run_frame()
                frames += 1
                self._frame_clock += frame_sec
                now = time.perf_counter()
            if self.turbo:
                self._blit()
            elif self.frame_skip and (self._fps_frames % (self.frame_skip + 1)):
                pass
            else:
                self._blit()
            self._update_fps(frames)
            self._autosave_frames += frames
            if self._autosave_frames >= 600:
                self._autosave_frames = 0
                self._save_battery()
        except Exception as e:
            self.running = False
            self.status_var.set(f"emulation error: {e}")
        now = time.perf_counter()
        if now - self._frame_clock > frame_sec * 2:
            # Drop wall-clock debt, not emulated cycles. Start immediately
            # rather than adding another idle frame to an overloaded core.
            self._frame_clock = now
        delay = max(0.0, self._frame_clock - now)
        self._reschedule(max(0, math.ceil(delay * 1000)))

    def _reschedule(self, delay_ms):
        try:
            self.root.after(delay_ms, self._frame_tick)
        except tk.TclError:
            pass

    def _blit(self):
        if self.nes is None:
            return
        fb = self.nes.ppu.framebuffer
        rt, gt, bt = _PAL_RGB_TABLES[self.nes.ppu.emphasis]
        try:
            if self._ppm is None:
                self._ppm = bytearray(_PPM_HEADER + bytes(SCREEN_W * SCREEN_H * 3))
            body = self._ppm
            off = len(_PPM_HEADER)
            # Three C-level translates + strided slice writes instead of a
            # 61,440-iteration Python loop per frame.
            body[off::3] = fb.translate(rt)
            body[off + 1::3] = fb.translate(gt)
            body[off + 2::3] = fb.translate(bt)
            # Two persistent images: allocating new ones for each frame costs
            # more than drawing them, on Aqua especially.
            if self._frame_img is None:
                self._frame_img = tk.PhotoImage(width=SCREEN_W, height=SCREEN_H)
                self.photo = tk.PhotoImage(width=SCREEN_W * self.scale,
                                           height=SCREEN_H * self.scale)
                self.canvas.itemconfig(self.canvas_img, image=self.photo)
            if self.scale == 1:
                self.photo.configure(data=bytes(body), format="PPM")
            else:
                self._frame_img.configure(data=bytes(body), format="PPM")
                self.root.tk.call(self.photo, "copy", self._frame_img, "-zoom",
                                  self.scale, self.scale, "-compositingrule",
                                  "set")
        except tk.TclError:
            # Conservative fallback for Tk builds without binary PPM support.
            pal = NES_PALETTE_HEX
            rows = []
            for y in range(SCREEN_H):
                off = y * SCREEN_W
                rows.append("{" + " ".join(
                    pal[fb[off + x] & 0x3F] for x in range(SCREEN_W)) + "}")
            tmp = tk.PhotoImage(width=SCREEN_W, height=SCREEN_H)
            tmp.put(" ".join(rows))
            self.photo = tmp.zoom(self.scale, self.scale)
            self.canvas.itemconfig(self.canvas_img, image=self.photo)


# =============================================================================
#  Command line
# =============================================================================

USAGE = f"""{WINDOW_TITLE} (build {APP_BUILD})

  luiginesemu.py <rom.nes|rom.fds> [options]

Options
  --scale N        window zoom 1-4 (default {SCALE})
  --region R       auto | ntsc | pal | dendy (default auto)
  --pal60          run PAL/Dendy timing at 60 Hz
  --console C      auto | nes | famicom (default auto)
  --headless       no window; needs --frames
  --frames N       frames to run in headless mode
  -h, --help       this text

FDS images need disksys.rom next to the image or in the working directory.
"""


def _parse_args(argv):
    opts = {"rom": None, "scale": 0, "region": "auto", "console": "auto",
            "pal60": False, "headless": False, "frames": 0, "help": False}
    it = iter(argv)
    for arg in it:
        if arg in ("-h", "--help"):
            opts["help"] = True
        elif arg == "--headless":
            opts["headless"] = True
        elif arg == "--pal60":
            opts["pal60"] = True
        elif arg == "--scale":
            try:
                opts["scale"] = max(1, min(4, int(next(it, "2"))))
            except ValueError:
                pass
        elif arg == "--region":
            value = next(it, "auto").lower()
            opts["region"] = value if value in TIMINGS or value == "auto" else "auto"
        elif arg == "--console":
            value = next(it, "auto").lower()
            opts["console"] = value if value in ("nes", "famicom") else "auto"
        elif arg == "--frames":
            try:
                opts["frames"] = max(0, int(next(it, "0")))
            except ValueError:
                pass
        elif not arg.startswith("-") and opts["rom"] is None:
            opts["rom"] = arg
    return opts


def _headless_boot(path, frames, region, pal60, console="auto"):
    """Boot without a window and report, so a bad build is obvious."""
    try:
        nes = NES(path, None, region, pal60, console)
    except Exception as e:
        print(f"BOOT FAILED: {e}", file=sys.stderr)
        return 1
    print(f"boot pc ${nes.boot_pc:04X}  mapper {nes.rom.header.mapper}  "
          f"{nes.console} region {nes.region}  prg {len(nes.rom.prg) // 1024}K  "
          f"chr {len(nes.rom.chr) // 1024}K  battery {nes.rom.header.battery}")
    if nes.mapper.fallback_from:
        print(f"note: {nes.mapper.fallback_from} fell back to NROM")
    if nes.boot_pc < 0x8000:
        print(f"note: reset vector ${nes.boot_pc:04X} is outside cartridge space")
    started = time.perf_counter()
    for _ in range(max(1, frames)):
        nes.run_frame()
    elapsed = time.perf_counter() - started
    crc = zlib.crc32(nes.ppu.framebuffer) & 0xFFFFFFFF
    fps = max(1, frames) / elapsed if elapsed else 0.0
    print(f"ran {max(1, frames)} frames in {elapsed:.2f}s ({fps:.1f} fps), "
          f"cpu cycles {nes.cpu.cycles}, pc ${nes.cpu.pc:04X}, "
          f"frame crc {crc:08x}")
    print(f"target {1 / nes.frame_sec:.2f} fps; core budget {elapsed * 1000 / max(1, frames):.2f} ms/frame; "
          f"{'PASS' if fps >= 1 / nes.frame_sec else 'BELOW TARGET'} (headless)")
    if nes.cpu.jammed:
        print("note: CPU jammed on an unofficial halt opcode")
    return 0


def main():
    opts = _parse_args(sys.argv[1:])
    if opts["help"]:
        print(USAGE)
        return 0
    if sys.version_info < (3, 9):
        print(f"{WINDOW_TITLE} requires Python 3.9+, got {sys.version}",
              file=sys.stderr)
        return 1
    rom = opts["rom"]
    if opts["headless"]:
        if not rom:
            print("--headless needs a ROM path", file=sys.stderr)
            return 2
        return _headless_boot(rom, opts["frames"] or 60,
                              opts["region"], opts["pal60"], opts["console"])
    if tk is None:
        print(_missing_tk_hint(), file=sys.stderr)
        return 1
    _host_setup()
    try:
        root = tk.Tk()
    except tk.TclError as e:
        print(f"{WINDOW_TITLE}: no display ({e}); try --headless", file=sys.stderr)
        return 1
    EmuApp(root, rom, opts["scale"], opts["region"], opts["console"],
           opts["pal60"])
    root.mainloop()
    return 0


if __name__ == "__main__":
    raise SystemExit(main())