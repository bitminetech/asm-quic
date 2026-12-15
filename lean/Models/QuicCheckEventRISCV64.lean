import Models.QuicStreamLostRISCV64
import Models.RISCV64WordRAM
import Expected.QuicCheckEventImages

noncomputable section
namespace Quic.CheckEvent.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

open Quic.StreamLoss.RVBody (Site Encoding fetchDecode expand executeBody)
def sites : List Site :=
  [⟨0, .compressed 0x1141, .C_ADDI (-16, r 2)⟩,
   ⟨2, .compressed 0xe406, .C_SDSP (1, r 1)⟩,
   ⟨4, .standard 0x0005b383, .LOAD (0, r 11, r 7, false, 8)⟩,
   ⟨8, .compressed 0x42c1, .C_LI (16, r 5)⟩,
   ⟨10, .standard 0x0c53e663, .BTYPE (204, r 5, r 7, .BLTU)⟩,
   ⟨14, .standard 0x00053e03, .LOAD (0, r 10, r 28, false, 8)⟩,
   ⟨18, .standard 0x0c5e6263, .BTYPE (196, r 5, r 28, .BLTU)⟩,
   ⟨22, .standard 0x007e7313, .ITYPE (7, r 28, r 6, .ANDI)⟩,
   ⟨26, .standard 0x0a031e63, .BTYPE (188, r 0, r 6, .BNE)⟩,
   ⟨30, .standard 0x0bc3ec63, .BTYPE (184, r 28, r 7, .BLTU)⟩,
   ⟨34, .standard 0x00853283, .LOAD (8, r 10, r 5, false, 8)⟩,
   ⟨38, .compressed 0x4305, .C_LI (1, r 6)⟩,
   ⟨40, .standard 0x02628563, .BTYPE (42, r 6, r 5, .BEQ)⟩,
   ⟨44, .compressed 0x4309, .C_LI (2, r 6)⟩,
   ⟨46, .standard 0x04628463, .BTYPE (72, r 6, r 5, .BEQ)⟩,
   ⟨50, .compressed 0x430d, .C_LI (3, r 6)⟩,
   ⟨52, .standard 0x06628163, .BTYPE (98, r 6, r 5, .BEQ)⟩,
   ⟨56, .compressed 0x4311, .C_LI (4, r 6)⟩,
   ⟨58, .standard 0x06628363, .BTYPE (102, r 6, r 5, .BEQ)⟩,
   ⟨62, .compressed 0x4315, .C_LI (5, r 6)⟩,
   ⟨64, .standard 0x06628b63, .BTYPE (118, r 6, r 5, .BEQ)⟩,
   ⟨68, .compressed 0x4319, .C_LI (6, r 6)⟩,
   ⟨70, .standard 0x06628c63, .BTYPE (120, r 6, r 5, .BEQ)⟩,
   ⟨74, .compressed 0x431d, .C_LI (7, r 6)⟩,
   ⟨76, .standard 0x06628963, .BTYPE (114, r 6, r 5, .BEQ)⟩,
   ⟨80, .compressed 0xa059, .C_J (67)⟩,
   ⟨82, .standard 0x04000313, .ITYPE (64, r 0, r 6, .ADDI)⟩,
   ⟨86, .standard 0x086e6063, .BTYPE (128, r 6, r 28, .BLTU)⟩,
   ⟨90, .standard 0x03853283, .LOAD (56, r 10, r 5, false, 8)⟩,
   ⟨94, .compressed 0x6341, .C_LUI (16, r 6)⟩,
   ⟨96, .standard 0x0662fb63, .BTYPE (118, r 6, r 5, .BGEU)⟩,
   ⟨100, .standard 0x04028293, .ITYPE (64, r 5, r 5, .ADDI)⟩,
   ⟨104, .standard 0x065e6763, .BTYPE (110, r 5, r 28, .BLTU)⟩,
   ⟨108, .compressed 0x0561, .C_ADDI (24, r 10)⟩,
   ⟨110, .compressed 0x85b2, .C_MV (r 11, r 12)⟩,
   ⟨112, .standard 0xf61ff0ef, .JAL (-160, r 1)⟩,
   ⟨116, .compressed 0xa0ad, .C_J (53)⟩,
   ⟨118, .standard 0x07800313, .ITYPE (120, r 0, r 6, .ADDI)⟩,
   ⟨122, .standard 0x046e1e63, .BTYPE (92, r 6, r 28, .BNE)⟩,
   ⟨126, .standard 0x04053283, .LOAD (64, r 10, r 5, false, 8)⟩,
   ⟨130, .standard 0x03000313, .ITYPE (48, r 0, r 6, .ADDI)⟩,
   ⟨134, .standard 0x04536863, .BTYPE (80, r 5, r 6, .BLTU)⟩,
   ⟨138, .standard 0x02050513, .ITYPE (32, r 10, r 10, .ADDI)⟩,
   ⟨142, .compressed 0x85b2, .C_MV (r 11, r 12)⟩,
   ⟨144, .standard 0xf41ff0ef, .JAL (-192, r 1)⟩,
   ⟨148, .compressed 0xa0a9, .C_J (37)⟩,
   ⟨150, .standard 0x02000313, .ITYPE (32, r 0, r 6, .ADDI)⟩,
   ⟨154, .standard 0x026e1e63, .BTYPE (60, r 6, r 28, .BNE)⟩,
   ⟨158, .compressed 0xa815, .C_J (26)⟩,
   ⟨160, .standard 0x02000313, .ITYPE (32, r 0, r 6, .ADDI)⟩,
   ⟨164, .standard 0x026e6963, .BTYPE (50, r 6, r 28, .BLTU)⟩,
   ⟨168, .standard 0x01853283, .LOAD (24, r 10, r 5, false, 8)⟩,
   ⟨172, .standard 0x406e0333, .RTYPE (r 6, r 28, r 6, .SUB)⟩,
   ⟨176, .standard 0x02536363, .BTYPE (38, r 5, r 6, .BLTU)⟩,
   ⟨180, .compressed 0xa839, .C_J (15)⟩,
   ⟨182, .compressed 0x4361, .C_LI (24, r 6)⟩,
   ⟨184, .standard 0x006e1f63, .BTYPE (30, r 6, r 28, .BNE)⟩,
   ⟨188, .compressed 0xa819, .C_J (11)⟩,
   ⟨190, .standard 0x02000313, .ITYPE (32, r 0, r 6, .ADDI)⟩,
   ⟨194, .standard 0x006e1a63, .BTYPE (20, r 6, r 28, .BNE)⟩,
   ⟨198, .standard 0x01853283, .LOAD (24, r 10, r 5, false, 8)⟩,
   ⟨202, .standard 0x03e2d293, .SHIFTIOP (62, r 5, r 5, .SRLI)⟩,
   ⟨206, .standard 0x00029463, .BTYPE (8, r 0, r 5, .BNE)⟩,
   ⟨210, .compressed 0x4285, .C_LI (1, r 5)⟩,
   ⟨212, .compressed 0xa011, .C_J (2)⟩,
   ⟨214, .compressed 0x4281, .C_LI (0, r 5)⟩,
   ⟨216, .standard 0x00563023, .STORE (0, r 5, r 12, 8)⟩,
   ⟨220, .compressed 0x4501, .C_LI (0, r 10)⟩,
   ⟨222, .compressed 0x60a2, .C_LDSP (1, r 1)⟩,
   ⟨224, .compressed 0x0141, .C_ADDI (16, r 2)⟩,
   ⟨226, .compressed 0x8082, .C_JR (r 1)⟩]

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

end Quic.CheckEvent.RVBody
