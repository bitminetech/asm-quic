import Proofs.QuicPacketBuildZeroFacts

namespace Quic.PacketBuild.Registered

open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt submem)

variable {p : Profile} {b : Buffers} {m s t : Bytes} {xs : List (Nat × Address)}

def cleared (b : Buffers) (m : Bytes) : Bytes :=
  fun i => if b.packet.toNat ≤ i ∧ i < b.packet.toNat + 160 then 0 else m i

theorem cleared_word (g : Geometry p b) (m : Bytes) {i : Nat} (fit : i+8 ≤ 160) :
    wordAt (cleared b m) (b.packet + BitVec.ofNat 64 i) = 0 := by
  have h : wordAt (cleared b m) (b.packet + BitVec.ofNat 64 i) =
      wordAt (fun _ => 0) (b.packet + BitVec.ofNat 64 i) := by
    apply sameWord g.record (Quic.HeapAlloc.Registered.inside_offset g.record fit (by decide))
    intro x hit
    exact if_pos hit
  have zero (v : Address) : wordAt (fun _ => 0) v = 0 := by
    exact (by decide +kernel : wordAt (fun _ => 0) 0 = 0)
  exact h.trans (zero _)

theorem Installed.clear (h : Installed p b m s xs) (g : Geometry p b)
    {prior after : Address → BitVec 8}
    (before : ∀ v : Address, s v.toNat = UInt8.ofBitVec (prior v))
    (post : ∀ v : Address, t v.toNat = UInt8.ofBitVec (after v))
    (done : Zero.Zeroed prior after b.packet 160) :
    Installed p b (cleared b m) t xs := by
  refine ⟨?_,?_,h.aligned⟩
  · intro v away
    rw [post,done,cleared,← h.outside v away,before]
    by_cases hit : Zero.Inside b.packet 160 v
    · rw [if_pos hit]; unfold Zero.Inside at hit;rw [if_pos hit];rfl
    · rw [if_neg hit];unfold Zero.Inside at hit;rw [if_neg hit]
  · intro d w mem
    refine (sameWord g.scratch (h.aligned d w mem).1 ?_).trans (h.value d w mem)
    intro v hit
    have miss : ¬ Zero.Inside b.packet 160 v := by
      intro bad
      exact (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 (b.stack p)
        (by simp) v bad (submem (Geometry.scratchStack p b) hit)
    rw [post,done,if_neg miss,before]

end Quic.PacketBuild.Registered
