import Proofs.QuicAppFramesRestore
import Proofs.QuicAppFramesCells

namespace Quic.AppFrames.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt wordWritten submem)

def Buffers.atByte (b : Buffers) (n : Nat) := b.cursor + BitVec.ofNat 64 n

theorem includes {base : Address} {n m : Nat} (fit : n ≤ m) : inside ⟨base,m⟩ base n :=
  ⟨Nat.le_refl _,Nat.add_le_add_left fit _⟩

def reported (b : Buffers) (m : Bytes) (n : Nat) :=
  Quic.StreamFree.Registered.written m b.report (BitVec.ofNat 64 n)

variable {p : Profile} {b : Buffers} {m t : Bytes} {slots : List (Nat × Address)}
    {n : Nat} {v : Address}

theorem cursorDiff (b : Buffers) (n : Nat) :
    b.atByte n - b.cursor = BitVec.ofNat 64 n := by
  rw [Buffers.atByte,BitVec.add_comm,BitVec.add_sub_cancel]

theorem reportWrite (p : Profile) (b : Buffers) : writes p b b.report 8 :=
  .inr (.inr (.inr (.inl (includes (Nat.le_refl 8)))))

theorem reportWord (m : Bytes) (b : Buffers) (n : Nat) :
    wordAt (reported b m n) b.report = BitVec.ofNat 64 n :=
  wordWritten _ _ _

theorem outsideReport (away : ¬ b.counts.Contains v) :
    reported b m n v.toNat = m v.toNat := by
  change ¬ (b.report.toNat ≤ v.toNat ∧ v.toNat < b.report.toNat+8) at away
  simp only [reported,Quic.StreamFree.Registered.written,Quic.HeapAlloc.Write.apply,away,if_false]

theorem Geometry.countStack (g : Geometry p b) : b.counts.Disjoint (b.stack p) :=
  (List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp
    (List.pairwise_cons.mp g.apart).2).2).2).1 _ (by simp)

theorem Saved.report (h : Saved p b m slots) (g : Geometry p b)
    (bounds : ∀ i z, (i,z) ∈ slots → i + 8 ≤ frame p)
    (stores : t = reported b m n) : Saved p b t slots := by
  apply h.keep bounds g
  intro v hit
  rw [stores]
  exact outsideReport fun bad => g.countStack v bad (submem (Geometry.scratchStack _ _) hit)

end Quic.AppFrames.Registered
