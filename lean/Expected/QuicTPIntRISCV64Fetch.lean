import Models.RISCV64StableRAM

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

inductive Encoding where
  | compressed (word : BitVec 16)
  | standard (word : BitVec 32)

def Encoding.bytes : Encoding → List (BitVec 8)
  | .compressed w => [w.truncate 8, (w >>> 8).truncate 8]
  | .standard w => [w.truncate 8, (w >>> 8).truncate 8, (w >>> 16).truncate 8, (w >>> 24).truncate 8]

structure Site where
  offset : Nat
  encoding : Encoding
  decoded : instruction

/-- Linked Linux RV64 image, preserving the actual compressed instruction encodings. -/
def sites : List Site :=
  [⟨0x000, .compressed 0x7131, .C_ADDI16SP (-12)⟩,
   ⟨0x002, .compressed 0xe006, .C_SDSP (0, r 1)⟩,
   ⟨0x004, .compressed 0xe422, .C_SDSP (1, r 8)⟩,
   ⟨0x006, .compressed 0xe826, .C_SDSP (2, r 9)⟩,
   ⟨0x008, .compressed 0xec4a, .C_SDSP (3, r 18)⟩,
   ⟨0x00a, .compressed 0xf04e, .C_SDSP (4, r 19)⟩,
   ⟨0x00c, .compressed 0xf452, .C_SDSP (5, r 20)⟩,
   ⟨0x00e, .compressed 0xf856, .C_SDSP (6, r 21)⟩,
   ⟨0x010, .compressed 0xfc5a, .C_SDSP (7, r 22)⟩,
   ⟨0x012, .compressed 0xe0de, .C_SDSP (8, r 23)⟩,
   ⟨0x014, .compressed 0xe4e2, .C_SDSP (9, r 24)⟩,
   ⟨0x016, .compressed 0xe8e6, .C_SDSP (10, r 25)⟩,
   ⟨0x018, .compressed 0xecea, .C_SDSP (11, r 26)⟩,
   ⟨0x01a, .compressed 0xf0ee, .C_SDSP (12, r 27)⟩,
   ⟨0x01c, .standard 0x00053903, .LOAD (0, r 10, r 18, false, 8)⟩,
   ⟨0x020, .compressed 0x6184, .C_LD (0, c 3, c 1)⟩,
   ⟨0x022, .standard 0x00063983, .LOAD (0, r 12, r 19, false, 8)⟩,
   ⟨0x026, .compressed 0x8a36, .C_MV (r 20, r 13)⟩,
   ⟨0x028, .compressed 0x852e, .C_MV (r 10, r 11)⟩,
   ⟨0x02a, .compressed 0x012c, .C_ADDI4SPN (c 3, 34)⟩,
   ⟨0x02c, .standard 0x994fc0ef, .JAL (-15980, r 1)⟩,
   ⟨0x030, .compressed 0x85ca, .C_MV (r 11, r 18)⟩,
   ⟨0x032, .compressed 0x1888, .C_ADDI4SPN (c 2, 28)⟩,
   ⟨0x034, .compressed 0xe92e, .C_SDSP (18, r 11)⟩,
   ⟨0x036, .compressed 0x4621, .C_LI (8, r 12)⟩,
   ⟨0x038, .compressed 0xed32, .C_SDSP (19, r 12)⟩,
   ⟨0x03a, .compressed 0xf92a, .C_SDSP (22, r 10)⟩,
   ⟨0x03c, .compressed 0x0908, .C_ADDI4SPN (c 2, 36)⟩,
   ⟨0x03e, .compressed 0x092c, .C_ADDI4SPN (c 3, 38)⟩,
   ⟨0x040, .compressed 0x1110, .C_ADDI4SPN (c 4, 40)⟩,
   ⟨0x042, .standard 0x9aefc0ef, .JAL (-15954, r 1)⟩,
   ⟨0x046, .compressed 0xc111, .C_BEQZ (2, c 2)⟩,
   ⟨0x048, .compressed 0x9002, .C_EBREAK ()⟩,
   ⟨0x04a, .compressed 0x754a, .C_LDSP (22, r 10)⟩,
   ⟨0x04c, .compressed 0x112c, .C_ADDI4SPN (c 3, 42)⟩,
   ⟨0x04e, .compressed 0x760a, .C_LDSP (20, r 12)⟩,
   ⟨0x050, .standard 0x00b566b3, .RTYPE (r 11, r 10, r 13, .OR)⟩,
   ⟨0x054, .compressed 0x8a9d, .C_ANDI (7, c 5)⟩,
   ⟨0x056, .compressed 0xea91, .C_BNEZ (10, c 5)⟩,
   ⟨0x058, .compressed 0x4721, .C_LI (8, r 14)⟩,
   ⟨0x05a, .standard 0x00e66863, .BTYPE (16, r 14, r 12, .BLTU)⟩,
   ⟨0x05e, .compressed 0x619c, .C_LD (0, c 3, c 7)⟩,
   ⟨0x060, .compressed 0xe11c, .C_SD (0, c 2, c 7)⟩,
   ⟨0x062, .compressed 0x0521, .C_ADDI (8, r 10)⟩,
   ⟨0x064, .compressed 0x05a1, .C_ADDI (8, r 11)⟩,
   ⟨0x066, .compressed 0x1661, .C_ADDI (-8, r 12)⟩,
   ⟨0x068, .compressed 0xbfcd, .C_J (-7)⟩,
   ⟨0x06a, .compressed 0xca09, .C_BEQZ (9, c 4)⟩,
   ⟨0x06c, .standard 0x0005c783, .LOAD (0, r 11, r 15, true, 1)⟩,
   ⟨0x070, .standard 0x00f50023, .STORE (0, r 15, r 10, 1)⟩,
   ⟨0x074, .compressed 0x0505, .C_ADDI (1, r 10)⟩,
   ⟨0x076, .compressed 0x0585, .C_ADDI (1, r 11)⟩,
   ⟨0x078, .compressed 0x167d, .C_ADDI (-1, r 12)⟩,
   ⟨0x07a, .compressed 0xbfc5, .C_J (-8)⟩,
   ⟨0x07c, .compressed 0x65aa, .C_LDSP (17, r 11)⟩,
   ⟨0x07e, .compressed 0xe92e, .C_SDSP (18, r 11)⟩,
   ⟨0x080, .compressed 0x4621, .C_LI (8, r 12)⟩,
   ⟨0x082, .compressed 0xed32, .C_SDSP (19, r 12)⟩,
   ⟨0x084, .compressed 0xf92a, .C_SDSP (22, r 10)⟩,
   ⟨0x086, .compressed 0x0908, .C_ADDI4SPN (c 2, 36)⟩,
   ⟨0x088, .compressed 0x092c, .C_ADDI4SPN (c 3, 38)⟩,
   ⟨0x08a, .compressed 0x1110, .C_ADDI4SPN (c 4, 40)⟩,
   ⟨0x08c, .standard 0x964fc0ef, .JAL (-16028, r 1)⟩,
   ⟨0x090, .compressed 0xc111, .C_BEQZ (2, c 2)⟩,
   ⟨0x092, .compressed 0x9002, .C_EBREAK ()⟩,
   ⟨0x094, .compressed 0x754a, .C_LDSP (22, r 10)⟩,
   ⟨0x096, .compressed 0x112c, .C_ADDI4SPN (c 3, 42)⟩,
   ⟨0x098, .compressed 0x760a, .C_LDSP (20, r 12)⟩,
   ⟨0x09a, .standard 0x00b566b3, .RTYPE (r 11, r 10, r 13, .OR)⟩,
   ⟨0x09e, .compressed 0x8a9d, .C_ANDI (7, c 5)⟩,
   ⟨0x0a0, .compressed 0xea91, .C_BNEZ (10, c 5)⟩,
   ⟨0x0a2, .compressed 0x4721, .C_LI (8, r 14)⟩,
   ⟨0x0a4, .standard 0x00e66863, .BTYPE (16, r 14, r 12, .BLTU)⟩,
   ⟨0x0a8, .compressed 0x619c, .C_LD (0, c 3, c 7)⟩,
   ⟨0x0aa, .compressed 0xe11c, .C_SD (0, c 2, c 7)⟩,
   ⟨0x0ac, .compressed 0x0521, .C_ADDI (8, r 10)⟩,
   ⟨0x0ae, .compressed 0x05a1, .C_ADDI (8, r 11)⟩,
   ⟨0x0b0, .compressed 0x1661, .C_ADDI (-8, r 12)⟩,
   ⟨0x0b2, .compressed 0xbfcd, .C_J (-7)⟩,
   ⟨0x0b4, .compressed 0xca09, .C_BEQZ (9, c 4)⟩,
   ⟨0x0b6, .standard 0x0005c783, .LOAD (0, r 11, r 15, true, 1)⟩,
   ⟨0x0ba, .standard 0x00f50023, .STORE (0, r 15, r 10, 1)⟩,
   ⟨0x0be, .compressed 0x0505, .C_ADDI (1, r 10)⟩,
   ⟨0x0c0, .compressed 0x0585, .C_ADDI (1, r 11)⟩,
   ⟨0x0c2, .compressed 0x167d, .C_ADDI (-1, r 12)⟩,
   ⟨0x0c4, .compressed 0xbfc5, .C_J (-8)⟩,
   ⟨0x0c6, .compressed 0x85a6, .C_MV (r 11, r 9)⟩,
   ⟨0x0c8, .compressed 0xe92e, .C_SDSP (18, r 11)⟩,
   ⟨0x0ca, .compressed 0x4621, .C_LI (8, r 12)⟩,
   ⟨0x0cc, .compressed 0xed32, .C_SDSP (19, r 12)⟩,
   ⟨0x0ce, .compressed 0xf92a, .C_SDSP (22, r 10)⟩,
   ⟨0x0d0, .compressed 0x0908, .C_ADDI4SPN (c 2, 36)⟩,
   ⟨0x0d2, .compressed 0x092c, .C_ADDI4SPN (c 3, 38)⟩,
   ⟨0x0d4, .compressed 0x1110, .C_ADDI4SPN (c 4, 40)⟩,
   ⟨0x0d6, .standard 0x91afc0ef, .JAL (-16102, r 1)⟩,
   ⟨0x0da, .compressed 0xc111, .C_BEQZ (2, c 2)⟩,
   ⟨0x0dc, .compressed 0x9002, .C_EBREAK ()⟩,
   ⟨0x0de, .compressed 0x754a, .C_LDSP (22, r 10)⟩,
   ⟨0x0e0, .compressed 0x112c, .C_ADDI4SPN (c 3, 42)⟩,
   ⟨0x0e2, .compressed 0x760a, .C_LDSP (20, r 12)⟩,
   ⟨0x0e4, .standard 0x00b566b3, .RTYPE (r 11, r 10, r 13, .OR)⟩,
   ⟨0x0e8, .compressed 0x8a9d, .C_ANDI (7, c 5)⟩,
   ⟨0x0ea, .compressed 0xea91, .C_BNEZ (10, c 5)⟩,
   ⟨0x0ec, .compressed 0x4721, .C_LI (8, r 14)⟩,
   ⟨0x0ee, .standard 0x00e66863, .BTYPE (16, r 14, r 12, .BLTU)⟩,
   ⟨0x0f2, .compressed 0x619c, .C_LD (0, c 3, c 7)⟩,
   ⟨0x0f4, .compressed 0xe11c, .C_SD (0, c 2, c 7)⟩,
   ⟨0x0f6, .compressed 0x0521, .C_ADDI (8, r 10)⟩,
   ⟨0x0f8, .compressed 0x05a1, .C_ADDI (8, r 11)⟩,
   ⟨0x0fa, .compressed 0x1661, .C_ADDI (-8, r 12)⟩,
   ⟨0x0fc, .compressed 0xbfcd, .C_J (-7)⟩,
   ⟨0x0fe, .compressed 0xca09, .C_BEQZ (9, c 4)⟩,
   ⟨0x100, .standard 0x0005c783, .LOAD (0, r 11, r 15, true, 1)⟩,
   ⟨0x104, .standard 0x00f50023, .STORE (0, r 15, r 10, 1)⟩,
   ⟨0x108, .compressed 0x0505, .C_ADDI (1, r 10)⟩,
   ⟨0x10a, .compressed 0x0585, .C_ADDI (1, r 11)⟩,
   ⟨0x10c, .compressed 0x167d, .C_ADDI (-1, r 12)⟩,
   ⟨0x10e, .compressed 0xbfc5, .C_J (-8)⟩,
   ⟨0x110, .compressed 0x188c, .C_ADDI4SPN (c 3, 28)⟩,
   ⟨0x112, .standard 0x40b50633, .RTYPE (r 11, r 10, r 12, .SUB)⟩,
   ⟨0x116, .compressed 0x4505, .C_LI (1, r 10)⟩,
   ⟨0x118, .standard 0x02c9ed63, .BTYPE (58, r 12, r 19, .BLTU)⟩,
   ⟨0x11c, .standard 0x00ca3023, .STORE (0, r 12, r 20, 8)⟩,
   ⟨0x120, .standard 0x008a0513, .ITYPE (8, r 20, r 10, .ADDI)⟩,
   ⟨0x124, .standard 0x00b566b3, .RTYPE (r 11, r 10, r 13, .OR)⟩,
   ⟨0x128, .compressed 0x8a9d, .C_ANDI (7, c 5)⟩,
   ⟨0x12a, .compressed 0xea91, .C_BNEZ (10, c 5)⟩,
   ⟨0x12c, .compressed 0x4721, .C_LI (8, r 14)⟩,
   ⟨0x12e, .standard 0x00e66863, .BTYPE (16, r 14, r 12, .BLTU)⟩,
   ⟨0x132, .compressed 0x619c, .C_LD (0, c 3, c 7)⟩,
   ⟨0x134, .compressed 0xe11c, .C_SD (0, c 2, c 7)⟩,
   ⟨0x136, .compressed 0x0521, .C_ADDI (8, r 10)⟩,
   ⟨0x138, .compressed 0x05a1, .C_ADDI (8, r 11)⟩,
   ⟨0x13a, .compressed 0x1661, .C_ADDI (-8, r 12)⟩,
   ⟨0x13c, .compressed 0xbfcd, .C_J (-7)⟩,
   ⟨0x13e, .compressed 0xca09, .C_BEQZ (9, c 4)⟩,
   ⟨0x140, .standard 0x0005c783, .LOAD (0, r 11, r 15, true, 1)⟩,
   ⟨0x144, .standard 0x00f50023, .STORE (0, r 15, r 10, 1)⟩,
   ⟨0x148, .compressed 0x0505, .C_ADDI (1, r 10)⟩,
   ⟨0x14a, .compressed 0x0585, .C_ADDI (1, r 11)⟩,
   ⟨0x14c, .compressed 0x167d, .C_ADDI (-1, r 12)⟩,
   ⟨0x14e, .compressed 0xbfc5, .C_J (-8)⟩,
   ⟨0x150, .compressed 0x4501, .C_LI (0, r 10)⟩,
   ⟨0x152, .compressed 0x6082, .C_LDSP (0, r 1)⟩,
   ⟨0x154, .compressed 0x6422, .C_LDSP (1, r 8)⟩,
   ⟨0x156, .compressed 0x64c2, .C_LDSP (2, r 9)⟩,
   ⟨0x158, .compressed 0x6962, .C_LDSP (3, r 18)⟩,
   ⟨0x15a, .compressed 0x7982, .C_LDSP (4, r 19)⟩,
   ⟨0x15c, .compressed 0x7a22, .C_LDSP (5, r 20)⟩,
   ⟨0x15e, .compressed 0x7ac2, .C_LDSP (6, r 21)⟩,
   ⟨0x160, .compressed 0x7b62, .C_LDSP (7, r 22)⟩,
   ⟨0x162, .compressed 0x6b86, .C_LDSP (8, r 23)⟩,
   ⟨0x164, .compressed 0x6c26, .C_LDSP (9, r 24)⟩,
   ⟨0x166, .compressed 0x6cc6, .C_LDSP (10, r 25)⟩,
   ⟨0x168, .compressed 0x6d66, .C_LDSP (11, r 26)⟩,
   ⟨0x16a, .compressed 0x7d86, .C_LDSP (12, r 27)⟩,
   ⟨0x16c, .compressed 0x6129, .C_ADDI16SP (12)⟩,
   ⟨0x16e, .compressed 0x8082, .C_JR (r 1)⟩]

def bytes : List (BitVec 8) := sites.flatMap (fun site => site.encoding.bytes)

def halfword (offset : Nat) : BitVec 16 := bytes[offset+1]! ++ bytes[offset]!

def decode (offset : Nat) : SailM instruction :=
  if isRVC (halfword offset) then encdec_compressed_backwards (halfword offset)
  else encdec_backwards (halfword (offset+2) ++ halfword offset)

def fetchDecode : SailM (Option instruction) := do
  match ← fetch () with
  | .F_RVC word => return some (← encdec_compressed_backwards word)
  | .F_Base word => return some (← encdec_backwards word)
  | _ => return none

def PartitionExpected : Prop :=
  bytes.length = 368 ∧
  ((sites.map fun site => site.encoding.bytes.length).scanl Nat.add 0) =
    sites.map Site.offset ++ [368]

def DecodeExpected : Prop :=
  ∀ (m : RAMMachine) (site : Site), site ∈ sites →
    (currentlyEnabled .Ext_Zca).run m = .ok true m →
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m →
    (decode site.offset).run m = .ok site.decoded m

def FetchExpected : Prop :=
  ∀ (mapping : LinuxMapping) (m : RAMMachine) (pc : Address) (site : Site),
    site ∈ sites → m.regs.get? .PC = some pc →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run m = .ok true m →
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m →
    InitialFetchGranules mapping m pc (halfword site.offset) (halfword (site.offset+2)) →
    fetchDecode.run m = .ok (some site.decoded) m

end Quic.TPInt.RISCV64
