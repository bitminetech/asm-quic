import Models.QuicStreamLostRISCV64
import Models.RISCV64WordRAM
import Expected.QuicLookupImages

noncomputable section
namespace Quic.Lookup.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

private abbrev r : BitVec 5 → regidx := .Regidx
private abbrev c : BitVec 3 → cregidx := .Cregidx

open Quic.Slot (TableKind)
open Quic.StreamLoss.RVBody (Site Encoding fetchDecode expand executeBody)
def sites : TableKind → List Site
  | .connection =>
    [⟨0, .compressed 0x1141, .C_ADDI (-16, r 2)⟩,
     ⟨2, .compressed 0xe406, .C_SDSP (1, r 1)⟩,
     ⟨4, .compressed 0x87b2, .C_MV (r 15, r 12)⟩,
     ⟨6, .compressed 0x86ae, .C_MV (r 13, r 11)⟩,
     ⟨8, .compressed 0x872a, .C_MV (r 14, r 10)⟩,
     ⟨10, .compressed 0x6805, .C_LUI (1, r 16)⟩,
     ⟨12, .standard 0x9d880813, .ITYPE (-1576, r 16, r 16, .ADDI)⟩,
     ⟨16, .compressed 0xe042, .C_SDSP (0, r 16)⟩,
     ⟨18, .compressed 0x860a, .C_MV (r 12, r 2)⟩,
     ⟨20, .standard 0x39870593, .ITYPE (920, r 14, r 11, .ADDI)⟩,
     ⟨24, .standard 0x39070513, .ITYPE (912, r 14, r 10, .ADDI)⟩,
     ⟨28, .standard 0xfa5ff0ef, .JAL (-92, r 1)⟩,
     ⟨32, .compressed 0x60a2, .C_LDSP (1, r 1)⟩,
     ⟨34, .compressed 0x0141, .C_ADDI (16, r 2)⟩,
     ⟨36, .compressed 0x8082, .C_JR (r 1)⟩]
  | .stream =>
    [⟨0, .compressed 0x1141, .C_ADDI (-16, r 2)⟩,
     ⟨2, .compressed 0xe406, .C_SDSP (1, r 1)⟩,
     ⟨4, .compressed 0x87b2, .C_MV (r 15, r 12)⟩,
     ⟨6, .compressed 0x86ae, .C_MV (r 13, r 11)⟩,
     ⟨8, .compressed 0x872a, .C_MV (r 14, r 10)⟩,
     ⟨10, .standard 0x16000813, .ITYPE (352, r 0, r 16, .ADDI)⟩,
     ⟨14, .compressed 0xe042, .C_SDSP (0, r 16)⟩,
     ⟨16, .compressed 0x860a, .C_MV (r 12, r 2)⟩,
     ⟨18, .standard 0x3a870593, .ITYPE (936, r 14, r 11, .ADDI)⟩,
     ⟨22, .standard 0x3a070513, .ITYPE (928, r 14, r 10, .ADDI)⟩,
     ⟨26, .standard 0xf77ff0ef, .JAL (-138, r 1)⟩,
     ⟨30, .compressed 0x60a2, .C_LDSP (1, r 1)⟩,
     ⟨32, .compressed 0x0141, .C_ADDI (16, r 2)⟩,
     ⟨34, .compressed 0x8082, .C_JR (r 1)⟩]

variable (k : TableKind)
def bytes : List (BitVec 8) := (sites k).flatMap (fun site => site.encoding.bytes)
def halfword (offset : Nat) : BitVec 16 :=
  let text := bytes k ++ (Linked.tail .linuxRV k).map UInt8.toBitVec
  text[offset+1]! ++ text[offset]!

def decode (offset : Nat) : SailM instruction :=
  if isRVC (halfword k offset) then encdec_compressed_backwards (halfword k offset)
  else encdec_backwards (halfword k (offset+2) ++ halfword k offset)

def PartitionExpected : Prop :=
  (((sites k).map fun site => site.encoding.bytes.length).scanl Nat.add 0) =
    (sites k).map Site.offset ++ [(bytes k).length]

def DecodeExpected : Prop :=
  ∀ (m : RAMMachine) (site : Site), site ∈ sites k →
    (currentlyEnabled .Ext_Zca).run m = .ok true m →
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m →
    (decode k site.offset).run m = .ok site.decoded m

def FetchExpected : Prop :=
  ∀ (mapping : LinuxMapping) (m : RAMMachine) (pc : Address) (site : Site),
    site ∈ sites k → m.regs.get? .PC = some pc →
    Sail.BitVec.access pc 0 = 0#1 →
    (currentlyEnabled .Ext_Zca).run m = .ok true m →
    (currentlyEnabled .Ext_Zicfilp).run m = .ok false m →
    InitialFetchGranules mapping m pc (halfword k site.offset) (halfword k (site.offset+2)) →
    fetchDecode.run m = .ok (some site.decoded) m

end Quic.Lookup.RVBody
