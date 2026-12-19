import Proofs.QuicFrameNewCidFrame
import Proofs.QuicStreamFreeSaved

namespace Quic.FrameNewCid.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event inside)
open Quic.StreamFree.Registered (submem subvalid subinside)

open Quic.StreamFree.Registered (wordAt written Spill wordWritten wordPreserved)

variable {prof : Profile} {p : Buffers} {v base : Address} {mem orig m : Bytes}
    {values : List Address} {lo hi i left right : Nat}


def View (p : Buffers) (mem m : Bytes) : Prop :=
  ∀ x : Address, p.input.Contains x ∨ p.arena.Contains x ∨ p.answer.Contains x ∨ p.source.Contains x →
    mem x.toNat = m x.toNat

theorem View.stack (h : View p mem m) (g : Geometry prof p)
    (ok : inside (p.stack prof) v 8) (w : Address) :
    View p (written mem v w) m := by
  intro x hx
  rw [← h x hx]
  unfold written Write.apply
  dsimp only
  rw [if_neg]
  intro overlap
  have hit := submem ok (x := x) overlap
  rcases hx with a|b|c|d
  · exact g.stackSep p.input (by simp) x hit a
  · exact g.stateSep _ (by simp) x b hit
  · exact g.outputSep _ (by simp) x c hit
  · exact g.stackSep p.source (by simp) x hit d

structure Cell (prof : Profile) (p : Buffers) (v : Address) : Prop where
  read : inside (p.stack prof) v 8
  write : inside (p.scratch prof) v 8
  fit : v.toNat + 8 ≤ 2^64
  aligned : v.toNat % 8 = 0

theorem Geometry.cell (g : Geometry prof p) {d : Nat}
    (eq : v = p.fp prof + BitVec.ofNat 64 d) (fit : d + 8 ≤ frame prof) (align : d % 8 = 0) :
    Cell prof p v := by
  have slot := g.frame_slot eq fit (by decide) align
  exact ⟨Geometry.inStack slot.1, slot.1, subvalid g.scratch slot.1, slot.2.2⟩

structure Saving (p : Buffers) (m : Bytes) (base : Address) (values : List Address)
    (lo hi : Nat) (mem : Bytes) : Prop where
  view : View p mem m
  words : ∀ j, lo ≤ j → j < hi → wordAt mem (base + BitVec.ofNat 64 (8*j)) = values[j]!

theorem Saving.start (p : Buffers) (mem : Bytes) (base : Address) (values : List Address) (i : Nat) :
    Saving p mem base values i i mem :=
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
    (allowed : inside p.answer v n ∨ inside p.arena v n ∨ inside (p.scratch prof) v n) {i : Nat} (lt : i < n) :
    Writable prof p (v + BitVec.ofNat 64 i) :=
  allowed.elim (fun x => .inr (.inl (offset_in g.answer x lt))) fun rest =>
    rest.elim (fun x => .inl (offset_in g.state x lt))
      (fun x => .inr (.inr (offset_in g.scratch x lt)))

end Quic.FrameNewCid.Registered
