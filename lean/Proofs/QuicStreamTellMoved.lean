import Proofs.QuicStreamTellMove

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (subvalid submem)
open Quic.HeapAlloc.Registered (offset_nat offset_in)

def copiedBytes (q : Move) (n : Nat) (m : Bytes) : Bytes := fun i =>
  if q.dst.toNat ≤ i ∧ i < q.dst.toNat+n then m (q.src.toNat+(i-q.dst.toNat)) else m i

def Moved (q : Move) (n : Nat) (t u : Bytes) :=
  ∀ v : Address, u v.toNat =
    if Copy.Inside q.dst n v then
      t (Copy.address q.src (v.toNat-q.dst.toNat)).toNat else t v.toNat

variable {b : Buffers} {q : Move} {n : Nat} {p : Profile} {t u m : Bytes}
    {slots : List (Nat × Address)}

theorem moved {before after : Copy.ByteMemory}
    (old : ∀ v : Address, t v.toNat = UInt8.ofBitVec (before v))
    (now : ∀ v : Address, u v.toNat = UInt8.ofBitVec (after v))
    (ok : Copy.Copied before after q.dst q.src n) :
    Moved q n t u := by
  intro v
  rw [now,ok]
  split <;> exact (old _).symm

theorem Installed.copy (bank : Installed p b m t slots) (g : Geometry p b)
    (r : PayloadRoom b q n) (run : Moved q n t u) :
    Installed p b (copiedBytes q n m) u slots := by
  refine ⟨?_,?_,bank.aligned⟩
  · intro v hv
    rw [run]
    unfold copiedBytes
    by_cases h : Copy.Inside q.dst n v
    · erw [if_pos h,if_pos h]
      have hi : v.toNat-q.dst.toNat < n := by unfold Copy.Inside at h;omega
      have src := subvalid g.state r.src
      have hit := offset_in g.state r.src hi
      have eq : (Copy.address q.src (v.toNat-q.dst.toNat)).toNat =
          q.src.toNat+(v.toNat-q.dst.toNat) := offset_nat src (w := 1) hi (by decide)
      erw [bank.state g _ hit,eq]
    · erw [if_neg h,if_neg h,bank.outside v hv]
  · intro d w hd
    refine (sameWord g.scratch (bank.aligned _ _ hd).1 ?_).trans (bank.value _ _ hd)
    intro v hv
    have miss : ¬ Copy.Inside q.dst n v := fun h =>
      (List.pairwise_cons.mp (List.pairwise_cons.mp g.apart).2).1 _ (by simp) v
        (submem r.dst h) (submem (Geometry.scratchStack _ _) hv)
    rw [run,if_neg miss]

end Quic.StreamTell.Registered
