import Proofs.QuicStreamNewBorrow

namespace Quic.StreamNew.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event inside)
open Quic.StreamFree.Registered (submem subvalid subinside)

open Quic.StreamFree.Registered (wordAt written Spill wordWritten wordPreserved)

variable {prof : Profile} {p : Buffers} {v base : Address} {mem orig m : Bytes}
    {values : List Address} {lo hi i left right : Nat}

structure Saving (p : Buffers) (m : Bytes) (base : Address) (values : List Address)
    (lo hi : Nat) (mem : Bytes) : Prop where
  view : View p mem m
  words : ∀ j, lo ≤ j → j < hi → wordAt mem (base + BitVec.ofNat 64 (8*j)) = values[j]!

theorem Saving.start (p : Buffers) (mem : Bytes) (base : Address) (values : List Address) (i : Nat) :
    Saving p (stateBytes mem p) base values i i mem :=
  ⟨fun _ _ => rfl,fun _ ge lt => False.elim (Nat.not_lt_of_ge ge lt)⟩

theorem Saving.step (h : Saving p m base values lo hi mem)
    (g : Geometry prof p) (addr : v = base + BitVec.ofNat 64 (8*i))
    (room : ∀ j < values.length, (base + BitVec.ofNat 64 (8*j)).toNat = base.toNat + 8*j)
    (cell : Cell prof p v) (bound : i < values.length) (limit : right ≤ values.length)
    (span : ∀ j, left ≤ j → j < right → j ≠ i → lo ≤ j ∧ j < hi) :
    Saving p m base values left right (written mem v values[i]!) := by
  subst v
  refine ⟨h.view.stack g cell.read _,?_⟩
  intro j ge lt
  by_cases eq : j = i
  · subst j; exact wordWritten _ _ _
  obtain ⟨a,b⟩ := span j ge lt eq
  rw [wordPreserved, h.words j a b]
  rw [room _ bound,room _ (by omega)]
  omega

theorem Saving.done (h : Saving p m base values 0 values.length mem) :
    View p mem m ∧ Spill base values mem :=
  ⟨h.view,fun i => h.words i (Nat.zero_le _)⟩

open Quic.HeapAlloc.Registered (offset_in)

theorem Geometry.write_byte (g : Geometry prof p) {n : Nat}
    (allowed : inside p.stateRegion v n ∨ inside (p.stackWrite prof) v n) {i : Nat} (lt : i < n) :
    mutableAt prof p (v + BitVec.ofNat 64 i) :=
  allowed.elim (fun x => .inl (offset_in g.stateValid x lt))
    (fun x => .inr (offset_in g.stackValidWrite x lt))

end Quic.StreamNew.Registered
