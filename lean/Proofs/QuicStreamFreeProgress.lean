import Proofs.QuicStreamFreeBorrow

namespace Quic.StreamFree.Registered

open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_in offset_nat)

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

theorem Geometry.offset_input (g : Geometry prof p) (r : Resources orig p)
    (stable : ∀ v, untouched prof p v → mem v.toNat = orig v.toNat) :
    wordAt mem p.offset = BitVec.ofNat 64 r.layout.stream := by
  rw [wordAt,← r.position,offsetWord]
  apply congrArg (BitVec.ofNat 64)
  apply StreamDropRx.readLE_agree
  intro i hi
  have atByte : p.offsetRegion.Contains (p.offset + BitVec.ofNat 64 i) := by
    have eq := offset_nat g.offsetValid (d := i) (w := 1) hi (by decide)
    change p.offsetRegion.Contains (p.offsetRegion.base + BitVec.ofNat 64 i)
    unfold Region.Contains
    rw [eq]
    have h : i < p.offsetRegion.size := hi
    omega
  have eq : (p.offset + BitVec.ofNat 64 i).toNat = p.offset.toNat + i :=
    offset_nat g.offsetValid (d := i) (w := 1) hi (by decide)
  rw [← eq]
  exact stable _ ⟨fun h => g.argumentsApart _ h atByte,
    fun h => g.offsetApart _ List.mem_cons_self _ atByte (stack_covered h)⟩

end Quic.StreamFree.Registered
