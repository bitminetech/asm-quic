import Models.RISCV64StableRAM

noncomputable section
namespace Quic.V2.RISCV64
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
  [⟨0x000, .compressed 0x7135, .C_ADDI16SP (-10)⟩,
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
   ⟨0x01c, .compressed 0x84aa, .C_MV (r 9, r 10)⟩,
   ⟨0x01e, .standard 0x0005b903, .LOAD (0, r 11, r 18, false, 8)⟩,
   ⟨0x022, .compressed 0x9926, .C_ADD (r 18, r 9)⟩,
   ⟨0x024, .compressed 0x89b2, .C_MV (r 19, r 12)⟩,
   ⟨0x026, .compressed 0x0110, .C_ADDI4SPN (c 4, 32)⟩,
   ⟨0x028, .standard 0xc38f40ef, .JAL (-48072, r 1)⟩,
   ⟨0x02c, .compressed 0xe925, .C_BNEZ (56, c 2)⟩,
   ⟨0x02e, .compressed 0x628a, .C_LDSP (16, r 5)⟩,
   ⟨0x030, .compressed 0x6a2a, .C_LDSP (17, r 20)⟩,
   ⟨0x032, .standard 0x00548533, .RTYPE (r 5, r 9, r 10, .ADD)⟩,
   ⟨0x036, .compressed 0x85ca, .C_MV (r 11, r 18)⟩,
   ⟨0x038, .standard 0x04b57463, .BTYPE (72, r 11, r 10, .BGEU)⟩,
   ⟨0x03c, .compressed 0xe92a, .C_SDSP (18, r 10)⟩,
   ⟨0x03e, .standard 0x40a586b3, .RTYPE (r 10, r 11, r 13, .SUB)⟩,
   ⟨0x042, .compressed 0x4721, .C_LI (8, r 14)⟩,
   ⟨0x044, .standard 0x00d77363, .BTYPE (6, r 13, r 14, .BGEU)⟩,
   ⟨0x048, .compressed 0x86ba, .C_MV (r 13, r 14)⟩,
   ⟨0x04a, .compressed 0xfcb6, .C_SDSP (15, r 13)⟩,
   ⟨0x04c, .compressed 0x1898, .C_ADDI4SPN (c 6, 28)⟩,
   ⟨0x04e, .compressed 0x4781, .C_LI (0, r 15)⟩,
   ⟨0x050, .standard 0x00f50833, .RTYPE (r 15, r 10, r 16, .ADD)⟩,
   ⟨0x054, .standard 0x00084803, .LOAD (0, r 16, r 16, true, 1)⟩,
   ⟨0x058, .standard 0x00f708b3, .RTYPE (r 15, r 14, r 17, .ADD)⟩,
   ⟨0x05c, .standard 0x01088023, .STORE (0, r 16, r 17, 1)⟩,
   ⟨0x060, .compressed 0x0785, .C_ADDI (1, r 15)⟩,
   ⟨0x062, .standard 0xfed7e7e3, .BTYPE (-18, r 13, r 15, .BLTU)⟩,
   ⟨0x066, .compressed 0x853a, .C_MV (r 10, r 14)⟩,
   ⟨0x068, .standard 0x00870593, .ITYPE (8, r 14, r 11, .ADDI)⟩,
   ⟨0x06c, .standard 0x01070613, .ITYPE (16, r 14, r 12, .ADDI)⟩,
   ⟨0x070, .standard 0xbf0f40ef, .JAL (-48144, r 1)⟩,
   ⟨0x074, .compressed 0xe511, .C_BNEZ (6, c 2)⟩,
   ⟨0x076, .compressed 0x660a, .C_LDSP (16, r 12)⟩,
   ⟨0x078, .compressed 0x65aa, .C_LDSP (17, r 11)⟩,
   ⟨0x07a, .compressed 0x654a, .C_LDSP (18, r 10)⟩,
   ⟨0x07c, .compressed 0x9532, .C_ADD (r 10, r 12)⟩,
   ⟨0x07e, .compressed 0xa019, .C_J (3)⟩,
   ⟨0x080, .compressed 0x4501, .C_LI (0, r 10)⟩,
   ⟨0x082, .compressed 0x4581, .C_LI (0, r 11)⟩,
   ⟨0x084, .compressed 0xc919, .C_BEQZ (11, c 2)⟩,
   ⟨0x086, .standard 0x409502b3, .RTYPE (r 9, r 10, r 5, .SUB)⟩,
   ⟨0x08a, .standard 0x0149b023, .STORE (0, r 20, r 19, 8)⟩,
   ⟨0x08e, .standard 0x00b9b423, .STORE (8, r 11, r 19, 8)⟩,
   ⟨0x092, .standard 0x0059b823, .STORE (16, r 5, r 19, 8)⟩,
   ⟨0x096, .compressed 0x4501, .C_LI (0, r 10)⟩,
   ⟨0x098, .compressed 0xa011, .C_J (2)⟩,
   ⟨0x09a, .compressed 0x4509, .C_LI (2, r 10)⟩,
   ⟨0x09c, .compressed 0x6082, .C_LDSP (0, r 1)⟩,
   ⟨0x09e, .compressed 0x6422, .C_LDSP (1, r 8)⟩,
   ⟨0x0a0, .compressed 0x64c2, .C_LDSP (2, r 9)⟩,
   ⟨0x0a2, .compressed 0x6962, .C_LDSP (3, r 18)⟩,
   ⟨0x0a4, .compressed 0x7982, .C_LDSP (4, r 19)⟩,
   ⟨0x0a6, .compressed 0x7a22, .C_LDSP (5, r 20)⟩,
   ⟨0x0a8, .compressed 0x7ac2, .C_LDSP (6, r 21)⟩,
   ⟨0x0aa, .compressed 0x7b62, .C_LDSP (7, r 22)⟩,
   ⟨0x0ac, .compressed 0x6b86, .C_LDSP (8, r 23)⟩,
   ⟨0x0ae, .compressed 0x6c26, .C_LDSP (9, r 24)⟩,
   ⟨0x0b0, .compressed 0x6cc6, .C_LDSP (10, r 25)⟩,
   ⟨0x0b2, .compressed 0x6d66, .C_LDSP (11, r 26)⟩,
   ⟨0x0b4, .compressed 0x7d86, .C_LDSP (12, r 27)⟩,
   ⟨0x0b6, .compressed 0x610d, .C_ADDI16SP (10)⟩,
   ⟨0x0b8, .compressed 0x8082, .C_JR (r 1)⟩]

def bytes : List (BitVec 8) := sites.flatMap (fun site => site.encoding.bytes)

def halfword (offset : Nat) : BitVec 16 :=
  if offset = 186 then 0x0013 else bytes[offset+1]! ++ bytes[offset]!

def decode (offset : Nat) : SailM instruction :=
  if isRVC (halfword offset) then encdec_compressed_backwards (halfword offset)
  else encdec_backwards (halfword (offset+2) ++ halfword offset)

def fetchDecode : SailM (Option instruction) := do
  match ← fetch () with
  | .F_RVC word => return some (← encdec_compressed_backwards word)
  | .F_Base word => return some (← encdec_backwards word)
  | _ => return none

def PartitionExpected : Prop :=
  bytes.length = 186 ∧
  ((sites.map fun site => site.encoding.bytes.length).scanl Nat.add 0) =
    sites.map Site.offset ++ [186]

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

end Quic.V2.RISCV64
