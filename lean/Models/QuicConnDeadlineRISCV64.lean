import Models.QuicStreamLostRISCV64
import Models.RISCV64WordRAM
import Expected.QuicConnDeadlineImages

noncomputable section
namespace Quic.ConnDeadline.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

open Quic.StreamLoss.RVBody (Site Encoding fetchDecode expand executeBody)
def sites : List Site :=
  [⟨0, .compressed 0x7179, .C_ADDI16SP (-3)⟩,
   ⟨2, .compressed 0xe006, .C_SDSP (0, r 1)⟩,
   ⟨4, .compressed 0xe426, .C_SDSP (1, r 9)⟩,
   ⟨6, .compressed 0xe84a, .C_SDSP (2, r 18)⟩,
   ⟨8, .compressed 0xec4e, .C_SDSP (3, r 19)⟩,
   ⟨10, .compressed 0x84aa, .C_MV (r 9, r 10)⟩,
   ⟨12, .compressed 0x892e, .C_MV (r 18, r 11)⟩,
   ⟨14, .compressed 0x89b2, .C_MV (r 19, r 12)⟩,
   ⟨16, .standard 0x0084b283, .LOAD (8, r 9, r 5, false, 8)⟩,
   ⟨20, .compressed 0x4315, .C_LI (5, r 6)⟩,
   ⟨22, .standard 0x00629863, .BTYPE (16, r 6, r 5, .BNE)⟩,
   ⟨26, .standard 0x0d090513, .ITYPE (208, r 18, r 10, .ADDI)⟩,
   ⟨30, .compressed 0x85ce, .C_MV (r 11, r 19)⟩,
   ⟨32, .standard 0xa71f00ef, .JAL (-62864, r 1)⟩,
   ⟨36, .compressed 0xa8b5, .C_J (62)⟩,
   ⟨38, .standard 0x7ff48513, .ITYPE (2047, r 9, r 10, .ADDI)⟩,
   ⟨42, .standard 0x10150513, .ITYPE (257, r 10, r 10, .ADDI)⟩,
   ⟨46, .compressed 0x85ce, .C_MV (r 11, r 19)⟩,
   ⟨48, .standard 0xa61f00ef, .JAL (-62880, r 1)⟩,
   ⟨52, .standard 0x7ff48513, .ITYPE (2047, r 9, r 10, .ADDI)⟩,
   ⟨56, .standard 0x10950513, .ITYPE (265, r 10, r 10, .ADDI)⟩,
   ⟨60, .compressed 0x85ce, .C_MV (r 11, r 19)⟩,
   ⟨62, .standard 0xa53f00ef, .JAL (-62894, r 1)⟩,
   ⟨66, .standard 0x7ff48513, .ITYPE (2047, r 9, r 10, .ADDI)⟩,
   ⟨70, .standard 0x12150513, .ITYPE (289, r 10, r 10, .ADDI)⟩,
   ⟨74, .compressed 0x85ce, .C_MV (r 11, r 19)⟩,
   ⟨76, .standard 0xa45f00ef, .JAL (-62908, r 1)⟩,
   ⟨80, .standard 0x7ff48513, .ITYPE (2047, r 9, r 10, .ADDI)⟩,
   ⟨84, .standard 0x12950513, .ITYPE (297, r 10, r 10, .ADDI)⟩,
   ⟨88, .compressed 0x85ce, .C_MV (r 11, r 19)⟩,
   ⟨90, .standard 0xa37f00ef, .JAL (-62922, r 1)⟩,
   ⟨94, .standard 0x7d848513, .ITYPE (2008, r 9, r 10, .ADDI)⟩,
   ⟨98, .compressed 0x85ce, .C_MV (r 11, r 19)⟩,
   ⟨100, .standard 0xa2df00ef, .JAL (-62932, r 1)⟩,
   ⟨104, .standard 0x56848513, .ITYPE (1384, r 9, r 10, .ADDI)⟩,
   ⟨108, .compressed 0x85ce, .C_MV (r 11, r 19)⟩,
   ⟨110, .standard 0xa23f00ef, .JAL (-62942, r 1)⟩,
   ⟨114, .standard 0x0484b283, .LOAD (72, r 9, r 5, false, 8)⟩,
   ⟨118, .standard 0x0102f293, .ITYPE (16, r 5, r 5, .ANDI)⟩,
   ⟨122, .standard 0x02029363, .BTYPE (38, r 0, r 5, .BNE)⟩,
   ⟨126, .standard 0x06893303, .LOAD (104, r 18, r 6, false, 8)⟩,
   ⟨130, .standard 0x3e800393, .ITYPE (1000, r 0, r 7, .ADDI)⟩,
   ⟨134, .standard 0x02730333, .MUL (r 7, r 6, r 6, ⟨.Low, .Signed, .Signed⟩)⟩,
   ⟨138, .standard 0x7ff48f93, .ITYPE (2047, r 9, r 31, .ADDI)⟩,
   ⟨142, .standard 0x119fb383, .LOAD (281, r 31, r 7, false, 8)⟩,
   ⟨146, .standard 0x00730533, .RTYPE (r 7, r 6, r 10, .ADD)⟩,
   ⟨150, .compressed 0xf02a, .C_SDSP (4, r 10)⟩,
   ⟨152, .compressed 0x1008, .C_ADDI4SPN (c 2, 8)⟩,
   ⟨154, .compressed 0x85ce, .C_MV (r 11, r 19)⟩,
   ⟨156, .standard 0x9f5f00ef, .JAL (-62988, r 1)⟩,
   ⟨160, .compressed 0x6082, .C_LDSP (0, r 1)⟩,
   ⟨162, .compressed 0x64a2, .C_LDSP (1, r 9)⟩,
   ⟨164, .compressed 0x6942, .C_LDSP (2, r 18)⟩,
   ⟨166, .compressed 0x69e2, .C_LDSP (3, r 19)⟩,
   ⟨168, .compressed 0x6145, .C_ADDI16SP (3)⟩,
   ⟨170, .compressed 0x8082, .C_JR (r 1)⟩]

def bytes : List (BitVec 8) := sites.flatMap (fun site => site.encoding.bytes)
def halfword (offset : Nat) : BitVec 16 :=
  let text := bytes
  text[offset+1]! ++ text[offset]!

def decode (offset : Nat) : SailM instruction :=
  if isRVC (halfword offset) then encdec_compressed_backwards (halfword offset)
  else encdec_backwards (halfword (offset+2) ++ halfword offset)

def PartitionExpected : Prop :=
  ((sites.map fun site => site.encoding.bytes.length).scanl Nat.add 0) =
    sites.map Site.offset ++ [(bytes).length]

def DecodeExpected : Prop :=
  ∀ (m : RAMMachine) (site : Site), site ∈ sites →
    (currentlyEnabled .Ext_Zca).run m = .ok true m →
    (currentlyEnabled .Ext_M).run m = .ok true m →
    (currentlyEnabled .Ext_Zmmul).run m = .ok true m →
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m →
    (decode site.offset).run m = .ok site.decoded m

def FetchExpected : Prop :=
  ∀ (mapping : LinuxMapping) (m : RAMMachine) (pc : Address) (site : Site),
    site ∈ sites → m.regs.get? .PC = some pc →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run m = .ok true m →
    (currentlyEnabled .Ext_M).run m = .ok true m →
    (currentlyEnabled .Ext_Zmmul).run m = .ok true m →
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m →
    InitialFetchGranules mapping m pc (halfword site.offset) (halfword (site.offset+2)) →
    fetchDecode.run m = .ok (some site.decoded) m

end Quic.ConnDeadline.RVBody
