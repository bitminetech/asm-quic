import Models.RISCV64StableRAM

noncomputable section
namespace Quic.MayElicit.RVImage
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
  [⟨0, .compressed 0x7139, .C_ADDI16SP (-4)⟩,
   ⟨2, .compressed 0xf806, .C_SDSP (6, r 1)⟩,
   ⟨4, .compressed 0xe02a, .C_SDSP (0, r 10)⟩,
   ⟨6, .compressed 0xe42e, .C_SDSP (1, r 11)⟩,
   ⟨8, .compressed 0xe832, .C_SDSP (2, r 12)⟩,
   ⟨10, .compressed 0xec36, .C_SDSP (3, r 13)⟩,
   ⟨12, .compressed 0xf03a, .C_SDSP (4, r 14)⟩,
   ⟨14, .compressed 0x102c, .C_ADDI4SPN (c 3, 10)⟩,
   ⟨16, .standard 0x9a0fb0ef, .JAL (-0x4e60, r 1)⟩,
   ⟨20, .compressed 0x6502, .C_LDSP (0, r 10)⟩,
   ⟨22, .compressed 0x65a2, .C_LDSP (1, r 11)⟩,
   ⟨24, .compressed 0x6642, .C_LDSP (2, r 12)⟩,
   ⟨26, .compressed 0x66e2, .C_LDSP (3, r 13)⟩,
   ⟨28, .compressed 0x7702, .C_LDSP (4, r 14)⟩,
   ⟨30, .standard 0x0085b283, .LOAD (8, r 11, r 5, false, 8)⟩,
   ⟨34, .standard 0x0062b293, .ITYPE (6, r 5, r 5, .SLTIU)⟩,
   ⟨38, .standard 0x0006b303, .LOAD (0, r 13, r 6, false, 8)⟩,
   ⟨42, .standard 0x00133313, .ITYPE (1, r 6, r 6, .SLTIU)⟩,
   ⟨46, .standard 0x0062e2b3, .RTYPE (r 6, r 5, r 5, .OR)⟩,
   ⟨50, .standard 0x0005b303, .LOAD (0, r 11, r 6, false, 8)⟩,
   ⟨54, .standard 0x00237313, .ITYPE (2, r 6, r 6, .ANDI)⟩,
   ⟨58, .standard 0x00063383, .LOAD (0, r 12, r 7, false, 8)⟩,
   ⟨62, .standard 0x0083f393, .ITYPE (8, r 7, r 7, .ANDI)⟩,
   ⟨66, .standard 0x00736333, .RTYPE (r 7, r 6, r 6, .OR)⟩,
   ⟨70, .standard 0x00603333, .RTYPE (r 6, r 0, r 6, .SLTU)⟩,
   ⟨74, .standard 0x7ff50f93, .ITYPE (2047, r 10, r 31, .ADDI)⟩,
   ⟨78, .standard 0x0b1fb383, .LOAD (177, r 31, r 7, false, 8)⟩,
   ⟨82, .standard 0x7ff50f93, .ITYPE (2047, r 10, r 31, .ADDI)⟩,
   ⟨86, .standard 0x0b9fbe03, .LOAD (185, r 31, r 28, false, 8)⟩,
   ⟨90, .standard 0x4b038e93, .ITYPE (1200, r 7, r 29, .ADDI)⟩,
   ⟨94, .standard 0x007eb3b3, .RTYPE (r 7, r 29, r 7, .SLTU)⟩,
   ⟨98, .standard 0x01de3e33, .RTYPE (r 29, r 28, r 28, .SLTU)⟩,
   ⟨102, .standard 0x01c3e3b3, .RTYPE (r 28, r 7, r 7, .OR)⟩,
   ⟨106, .standard 0x0013c393, .ITYPE (1, r 7, r 7, .XORI)⟩,
   ⟨110, .standard 0x00736333, .RTYPE (r 7, r 6, r 6, .OR)⟩,
   ⟨114, .standard 0x0062f2b3, .RTYPE (r 6, r 5, r 5, .AND)⟩,
   ⟨118, .compressed 0x7322, .C_LDSP (5, r 6)⟩,
   ⟨120, .standard 0x0062f2b3, .RTYPE (r 6, r 5, r 5, .AND)⟩,
   ⟨124, .standard 0x00573023, .STORE (0, r 5, r 14, 8)⟩,
   ⟨128, .compressed 0x4501, .C_LI (0, r 10)⟩,
   ⟨130, .compressed 0x70c2, .C_LDSP (6, r 1)⟩,
   ⟨132, .compressed 0x6121, .C_ADDI16SP 4⟩,
   ⟨134, .compressed 0x8082, .C_JR (r 1)⟩]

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
  sites.length = 43 ∧ bytes.length = 136 ∧
  ((sites.map fun site => site.encoding.bytes.length).scanl Nat.add 0) =
    sites.map Site.offset ++ [136]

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

end Quic.MayElicit.RVImage
