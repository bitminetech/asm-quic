import Proofs.QuicFrameCloseStorePlan
namespace Quic.FrameClose.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat offset_in)

variable {p : Profile} {b : Buffers} {xs : Stores} {v : Address}

def aboveTimer (p : Profile) (b : Buffers) (v : Address) :=
  (b.stack p).Contains v ∧ (b.fp p).toNat ≤ v.toNat

theorem clearOfWrites (g : Geometry p b) (h : untouched p b v ∨ aboveTimer p b v)
    {w : Address} (ok : destination p b w) : ¬ (Region.mk w 8).Contains v := by
  intro hit
  rcases h with h|⟨stack,above⟩
  · exact (ok.region g).elim (fun r => h.1 (submem r hit)) (fun r => h.2 (submem r hit))
  rcases ok with state|temp
  · exact g.stateApart (by simp) v (submem state.1 hit) stack
  have bound := (submem temp.1 hit).2
  change v.toNat < (b.stackBase p).toNat + 48 at bound
  have := g.childEnd
  omega

theorem unchangedByte (g : Geometry p b) (ok : allWords (destination p b) xs)
    (h : untouched p b v ∨ aboveTimer p b v) (m : Bytes) : applyWords m xs v.toNat = m v.toNat := by
  induction xs generalizing m with
  | nil => rfl
  | cons x xs ih =>
    change applyWords (written m x.1 x.2) xs v.toNat = _
    rw [ih (fun y hy => ok y (List.mem_cons_of_mem _ hy))]
    exact if_neg (clearOfWrites g h (ok x List.mem_cons_self))

theorem unchangedWord (g : Geometry p b) (ok : allWords (destination p b) xs)
    (hit : inside (b.stack p) v 8) (above : (b.fp p).toNat ≤ v.toNat) (m : Bytes) :
    wordAt (applyWords m xs) v = wordAt m v := by
  unfold wordAt
  apply congrArg (BitVec.ofNat 64)
  apply StreamDropRx.readLE_agree
  intro i hi
  have pos := offset_nat (subvalid g.stack hit) (d := i) (w := 1) hi (by decide)
  change (v + BitVec.ofNat 64 i).toNat = v.toNat + i at pos
  have keep := unchangedByte g ok (.inr ⟨offset_in g.stack hit hi,by rw [pos];omega⟩) m
  rw [pos] at keep
  exact keep

end Quic.FrameClose.Registered
