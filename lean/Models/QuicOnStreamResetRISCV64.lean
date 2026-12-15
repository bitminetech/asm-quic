import Models.QuicStreamLostRISCV64
import Models.RISCV64WordRAM
import Expected.QuicOnStreamResetImages

noncomputable section
namespace Quic.OnStreamReset.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

open Quic.StreamLoss.RVBody (Site Encoding fetchDecode expand executeBody)
def sites : List Site :=
  [⟨0, .compressed 0x1101, .C_ADDI (-32, r 2)⟩,
   ⟨2, .compressed 0xec06, .C_SDSP (3, r 1)⟩,
   ⟨4, .compressed 0xe82a, .C_SDSP (2, r 10)⟩,
   ⟨6, .compressed 0x862a, .C_MV (r 12, r 10)⟩,
   ⟨8, .compressed 0x852e, .C_MV (r 10, r 11)⟩,
   ⟨10, .compressed 0xe42a, .C_SDSP (1, r 10)⟩,
   ⟨12, .standard 0x01060593, .ITYPE (16, r 12, r 11, .ADDI)⟩,
   ⟨16, .compressed 0x860a, .C_MV (r 12, r 2)⟩,
   ⟨18, .standard 0xf1ef60ef, .JAL (-39138, r 1)⟩,
   ⟨22, .compressed 0x6582, .C_LDSP (0, r 11)⟩,
   ⟨24, .compressed 0xc599, .C_BEQZ (7, c 3)⟩,
   ⟨26, .compressed 0x6522, .C_LDSP (1, r 10)⟩,
   ⟨28, .compressed 0x858a, .C_MV (r 11, r 2)⟩,
   ⟨30, .compressed 0x6642, .C_LDSP (2, r 12)⟩,
   ⟨32, .compressed 0x0661, .C_ADDI (24, r 12)⟩,
   ⟨34, .standard 0x02e000ef, .JAL (46, r 1)⟩,
   ⟨38, .compressed 0x60e2, .C_LDSP (3, r 1)⟩,
   ⟨40, .compressed 0x6105, .C_ADDI16SP (2)⟩,
   ⟨42, .compressed 0x8082, .C_JR (r 1)⟩]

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

end Quic.OnStreamReset.RVBody
