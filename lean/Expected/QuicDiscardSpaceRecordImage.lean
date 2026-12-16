import Expected.QuicDiscardSpaceRecords

namespace Quic.DiscardSpace.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Load Profile)
open Quic.DropSpaceRecords.Registered (imageAt blocks offset)
open Quic.DropSpaceRecords.Linked (images)

variable {pr : Profile} {l : Load pr}

structure RecordImage (p : Buffers) (d : Children l) (read : Address → BitVec 8)
    (exec : Address → Prop) : Prop where
  placement : ∀ x ∈ images pr,
    (imageAt pr (recordBuffers p d) x).toNat = (x.entry : Int) + (d.load .records).slide.toInt
  mapping : ∀ block ∈ blocks pr (recordBuffers p d),
    let region := Region.mk block.1 block.2.length
    region.Valid ∧ region.Disjoint p.ram ∧ region.Disjoint p.input ∧
      region.Disjoint (p.stackRead pr) ∧
      ∀ j (hj : j < block.2.length), read (offset block.1 j) = block.2[j].toBitVec ∧
        exec (offset block.1 j)
  outside : ∀ x ∈ images pr, ¬ (Region.mk (imageAt pr (recordBuffers p d) x)
    (x.bytes.length + x.fetchSuffix.length)).Contains (continuation (d.load .records))

end Quic.DiscardSpace.Registered
