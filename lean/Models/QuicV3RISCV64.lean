import Models.QuicStreamLostRISCV64
import Models.RISCV64WordRAM
import Expected.QuicV3Images

noncomputable section
namespace Quic.V3.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

open Quic.StreamLoss.RVBody (Site Encoding fetchDecode expand executeBody)
def sites : List Site :=
  [⟨0, .standard 0x0005b283, .LOAD (0, r 11, r 5, false, 8)⟩,
   ⟨4, .compressed 0x658c, .C_LD (1, c 3, c 3)⟩,
   ⟨6, .compressed 0x430d, .C_LI (3, r 6)⟩,
   ⟨8, .standard 0x04b2f763, .BTYPE (78, r 11, r 5, .BGEU)⟩,
   ⟨12, .standard 0x005508b3, .RTYPE (r 5, r 10, r 17, .ADD)⟩,
   ⟨16, .standard 0x0008c683, .LOAD (0, r 17, r 13, true, 1)⟩,
   ⟨20, .standard 0x0066d713, .SHIFTIOP (6, r 13, r 14, .SRLI)⟩,
   ⟨24, .compressed 0x4805, .C_LI (1, r 16)⟩,
   ⟨26, .standard 0x00e81733, .RTYPE (r 14, r 16, r 14, .SLL)⟩,
   ⟨30, .standard 0x405587b3, .RTYPE (r 5, r 11, r 15, .SUB)⟩,
   ⟨34, .standard 0x02e7ea63, .BTYPE (52, r 14, r 15, .BLTU)⟩,
   ⟨38, .compressed 0x9716, .C_ADD (r 14, r 5)⟩,
   ⟨40, .standard 0x03f6f793, .ITYPE (63, r 13, r 15, .ANDI)⟩,
   ⟨44, .compressed 0x0285, .C_ADDI (1, r 5)⟩,
   ⟨46, .standard 0x00e2fb63, .BTYPE (22, r 14, r 5, .BGEU)⟩,
   ⟨50, .standard 0x005508b3, .RTYPE (r 5, r 10, r 17, .ADD)⟩,
   ⟨54, .standard 0x0008c883, .LOAD (0, r 17, r 17, true, 1)⟩,
   ⟨58, .compressed 0x07a2, .C_SLLI (8, r 15)⟩,
   ⟨60, .standard 0x0117e7b3, .RTYPE (r 17, r 15, r 15, .OR)⟩,
   ⟨64, .compressed 0x0285, .C_ADDI (1, r 5)⟩,
   ⟨66, .compressed 0xb7f5, .C_J (-10)⟩,
   ⟨68, .compressed 0xe21c, .C_SD (0, c 4, c 7)⟩,
   ⟨70, .compressed 0x0621, .C_ADDI (8, r 12)⟩,
   ⟨72, .compressed 0x137d, .C_ADDI (-1, r 6)⟩,
   ⟨74, .standard 0xfa031fe3, .BTYPE (-66, r 0, r 6, .BNE)⟩,
   ⟨78, .standard 0x00563023, .STORE (0, r 5, r 12, 8)⟩,
   ⟨82, .compressed 0x4501, .C_LI (0, r 10)⟩,
   ⟨84, .compressed 0x8082, .C_JR (r 1)⟩,
   ⟨86, .compressed 0x4509, .C_LI (2, r 10)⟩,
   ⟨88, .compressed 0x8082, .C_JR (r 1)⟩]

def bytes : List (BitVec 8) := sites.flatMap (fun site => site.encoding.bytes)
def halfword (offset : Nat) : BitVec 16 :=
  let text := bytes ++ (Linked.tail .linuxRV).map UInt8.toBitVec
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

end Quic.V3.RVBody
