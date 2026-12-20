import Proofs.QuicStreamFrameLocal
import Proofs.QuicStreamFrameRestore

namespace Quic.StreamFrame.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat)
open Quic.StreamFree.Registered (written wordAt wordWritten wordPreserved subvalid submem)

def reported (b : Buffers) (m : Bytes) (count advance : Address) : Bytes :=
  written (written m b.report count) (b.report+8) advance

variable {p : Profile} {b : Buffers} {m t : Bytes} {slots : List (Nat × Address)}
    {x y v : Address}

namespace Geometry
variable (g : Geometry p b)
include g

theorem firstCount : inside b.counts b.report 8 := by
  exact includes (by decide : 8 ≤ 16)

theorem lastCount : inside b.counts (b.report+8) 8 :=
  inside_offset g.counts (d := 8) (by change 8+8 ≤ 16;decide) (by decide)

theorem reportOffset : (b.report+8).toNat = b.report.toNat+8 :=
  offset_nat g.counts (d := 8) (w := 8) (by change 8+8 ≤ 16;decide) (by decide)

theorem countWords (m : Bytes) (x y : Address) :
    wordAt (reported b m x y) b.report = x ∧ wordAt (reported b m x y) (b.report+8) = y := by
  unfold reported
  exact ⟨(wordPreserved _ _ _ _ (.inr (Nat.le_of_eq g.reportOffset.symm))).trans (wordWritten _ _ _),
    wordWritten _ _ _⟩

theorem outsideReport (away : ¬ b.counts.Contains v) :
    reported b m x y v.toNat = m v.toNat := by
  have first : ¬ (b.report.toNat ≤ v.toNat ∧ v.toNat < b.report.toNat+8) :=
    fun a => away (submem g.firstCount a)
  have last : ¬ ((b.report+8).toNat ≤ v.toNat ∧ v.toNat < (b.report+8).toNat+8) :=
    fun a => away (submem g.lastCount a)
  simp only [reported,written,Quic.HeapAlloc.Write.apply,last,first,if_false]

theorem countStack : b.counts.Disjoint (b.stack p) :=
  (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).2).1 _
    (by simp)

theorem countRecord : b.record.Disjoint b.counts :=
  (List.pairwise_cons.mp g.apart).1 _ (by simp)

theorem countWire : b.wire.Disjoint b.counts :=
  (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 _ (by simp)

end Geometry

theorem Saved.report (h : Saved p b m slots) (g : Geometry p b)
    (bounds : ∀ i z, (i,z) ∈ slots → i + 8 ≤ frame p)
    (stores : t = reported b m x y) : Saved p b t slots := by
  apply h.keep bounds g
  intro v hit
  rw [stores]
  exact g.outsideReport fun bad => g.countStack v bad (submem (Geometry.scratchStack _ _) hit)

end Quic.StreamFrame.Registered
