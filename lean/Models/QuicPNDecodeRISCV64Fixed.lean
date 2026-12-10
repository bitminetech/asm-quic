import Models.RISCV64WordRAM

noncomputable section
namespace Quic.PNDecode.RISCV64Fixed

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

/-- Linked RV64GC bytes, excluding tail padding. -/
def bytes : List UInt8 :=
  [0x08, 0x61, 0x8c, 0x61, 0x10, 0x62, 0x13, 0x87, 0x85, 0xff, 0x1d, 0x9b,
   0x33, 0x33, 0xe0, 0x00, 0x05, 0x06, 0x85, 0x42, 0xfa, 0x12, 0x33, 0xb7,
   0xc2, 0x00, 0x33, 0x63, 0xe3, 0x00, 0x05, 0x47, 0x33, 0x17, 0xb7, 0x00,
   0xb3, 0x33, 0xe5, 0x00, 0x93, 0x57, 0x17, 0x00, 0x33, 0x58, 0xb6, 0x00,
   0x33, 0x18, 0xb8, 0x00, 0x2a, 0x98, 0xb3, 0x08, 0xf8, 0x00, 0x33, 0x3e,
   0x16, 0x01, 0x13, 0x4e, 0x1e, 0x00, 0xb3, 0x88, 0xe2, 0x40, 0xb3, 0x3e,
   0x18, 0x01, 0x33, 0x7e, 0xde, 0x01, 0xb3, 0x08, 0xf6, 0x00, 0xb3, 0xbe,
   0x08, 0x01, 0x33, 0x3f, 0xe8, 0x00, 0x33, 0x6f, 0xcf, 0x01, 0x13, 0x4f,
   0x1f, 0x00, 0xb3, 0xfe, 0xee, 0x01, 0x33, 0x0e, 0xc0, 0x41, 0xb3, 0x0e,
   0xd0, 0x41, 0x33, 0x7e, 0xc7, 0x01, 0xb3, 0x7e, 0xd7, 0x01, 0x72, 0x98,
   0x33, 0x08, 0xd8, 0x41, 0xb3, 0x38, 0x58, 0x00, 0xb3, 0xf8, 0x78, 0x00,
   0x93, 0xc8, 0x18, 0x00, 0xb3, 0x08, 0x10, 0x41, 0x93, 0xf8, 0x38, 0x00,
   0x33, 0x03, 0x60, 0x40, 0x13, 0x45, 0xf3, 0xff, 0xb3, 0xf8, 0xa8, 0x00,
   0x13, 0x75, 0x23, 0x00, 0x33, 0x65, 0x15, 0x01, 0x93, 0x38, 0x15, 0x00,
   0xb3, 0x08, 0x10, 0x41, 0x33, 0x78, 0x18, 0x01, 0x23, 0xb0, 0x06, 0x01,
   0x82, 0x80]

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx
inductive Encoding where
  | short (half : BitVec 16)
  | long (word : BitVec 32)

def Encoding.bytes : Encoding → List UInt8
  | .short w => [UInt8.ofNat w.toNat, UInt8.ofNat (w >>> (8 : Nat)).toNat]
  | .long w => [UInt8.ofNat w.toNat, UInt8.ofNat (w >>> (8 : Nat)).toNat,
      UInt8.ofNat (w >>> (16 : Nat)).toNat, UInt8.ofNat (w >>> (24 : Nat)).toNat]

def decodedSites : List (Nat × Encoding × instruction) :=
  [(0, .short 0x6108, .C_LD (0, c 2, c 2)),
   (2, .short 0x618c, .C_LD (0, c 3, c 3)),
   (4, .short 0x6210, .C_LD (0, c 4, c 4)),
   (6, .long 0xff858713, .ITYPE ((-8), r 11, r 14, .ADDI)),
   (10, .short 0x9b1d, .C_ANDI ((-25), c 6)),
   (12, .long 0x00e03333, .RTYPE (r 14, r 0, r 6, .SLTU)),
   (16, .short 0x0605, .C_ADDI (1, r 12)),
   (18, .short 0x4285, .C_LI (1, r 5)),
   (20, .short 0x12fa, .C_SLLI (62, r 5)),
   (22, .long 0x00c2b733, .RTYPE (r 12, r 5, r 14, .SLTU)),
   (26, .long 0x00e36333, .RTYPE (r 14, r 6, r 6, .OR)),
   (30, .short 0x4705, .C_LI (1, r 14)),
   (32, .long 0x00b71733, .RTYPE (r 11, r 14, r 14, .SLL)),
   (36, .long 0x00e533b3, .RTYPE (r 14, r 10, r 7, .SLTU)),
   (40, .long 0x00175793, .SHIFTIOP (1, r 14, r 15, .SRLI)),
   (44, .long 0x00b65833, .RTYPE (r 11, r 12, r 16, .SRL)),
   (48, .long 0x00b81833, .RTYPE (r 11, r 16, r 16, .SLL)),
   (52, .short 0x982a, .C_ADD (r 16, r 10)),
   (54, .long 0x00f808b3, .RTYPE (r 15, r 16, r 17, .ADD)),
   (58, .long 0x01163e33, .RTYPE (r 17, r 12, r 28, .SLTU)),
   (62, .long 0x001e4e13, .ITYPE (1, r 28, r 28, .XORI)),
   (66, .long 0x40e288b3, .RTYPE (r 14, r 5, r 17, .SUB)),
   (70, .long 0x01183eb3, .RTYPE (r 17, r 16, r 29, .SLTU)),
   (74, .long 0x01de7e33, .RTYPE (r 29, r 28, r 28, .AND)),
   (78, .long 0x00f608b3, .RTYPE (r 15, r 12, r 17, .ADD)),
   (82, .long 0x0108beb3, .RTYPE (r 16, r 17, r 29, .SLTU)),
   (86, .long 0x00e83f33, .RTYPE (r 14, r 16, r 30, .SLTU)),
   (90, .long 0x01cf6f33, .RTYPE (r 28, r 30, r 30, .OR)),
   (94, .long 0x001f4f13, .ITYPE (1, r 30, r 30, .XORI)),
   (98, .long 0x01eefeb3, .RTYPE (r 30, r 29, r 29, .AND)),
   (102, .long 0x41c00e33, .RTYPE (r 28, r 0, r 28, .SUB)),
   (106, .long 0x41d00eb3, .RTYPE (r 29, r 0, r 29, .SUB)),
   (110, .long 0x01c77e33, .RTYPE (r 28, r 14, r 28, .AND)),
   (114, .long 0x01d77eb3, .RTYPE (r 29, r 14, r 29, .AND)),
   (118, .short 0x9872, .C_ADD (r 16, r 28)),
   (120, .long 0x41d80833, .RTYPE (r 29, r 16, r 16, .SUB)),
   (124, .long 0x005838b3, .RTYPE (r 5, r 16, r 17, .SLTU)),
   (128, .long 0x0078f8b3, .RTYPE (r 7, r 17, r 17, .AND)),
   (132, .long 0x0018c893, .ITYPE (1, r 17, r 17, .XORI)),
   (136, .long 0x411008b3, .RTYPE (r 17, r 0, r 17, .SUB)),
   (140, .long 0x0038f893, .ITYPE (3, r 17, r 17, .ANDI)),
   (144, .long 0x40600333, .RTYPE (r 6, r 0, r 6, .SUB)),
   (148, .long 0xfff34513, .ITYPE ((-1), r 6, r 10, .XORI)),
   (152, .long 0x00a8f8b3, .RTYPE (r 10, r 17, r 17, .AND)),
   (156, .long 0x00237513, .ITYPE (2, r 6, r 10, .ANDI)),
   (160, .long 0x01156533, .RTYPE (r 17, r 10, r 10, .OR)),
   (164, .long 0x00153893, .ITYPE (1, r 10, r 17, .SLTIU)),
   (168, .long 0x411008b3, .RTYPE (r 17, r 0, r 17, .SUB)),
   (172, .long 0x01187833, .RTYPE (r 17, r 16, r 16, .AND)),
   (176, .long 0x0106b023, .STORE (0, r 16, r 13, 8)),
   (180, .short 0x8082, .C_JR (r 1))]

end Quic.PNDecode.RISCV64Fixed
