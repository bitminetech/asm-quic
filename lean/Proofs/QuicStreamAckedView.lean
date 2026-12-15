import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.Registered
open Quic.Baseline Quic.HeapAlloc
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

variable {p : Buffers} {pr : Profile} {a : Address} {n : Nat}

open Quic.RangesAdd (readWord)
variable {m u v : Bytes}

def View (p : Buffers) (m u : Bytes) : Prop := ∀ i < p.extent, m i = u i

theorem View.trans (a : View p m u) (b : View p u v) : View p m v :=
  fun i hi => (a i hi).trans (b i hi)

theorem View.word (h : View p m u) {i : Nat} (fit : i+8 ≤ p.extent) :
    readWord m i = readWord u i := by
  apply BitVec.eq_of_toNat_eq
  rw [StreamAdvance.wordNat,StreamAdvance.wordNat]
  exact StreamDropRx.readLE_agree fun j hj => h _ (by omega)

theorem View.write (h : View p m u) (w : Write) : View p (w.apply m) (w.apply u) := by
  intro i hi
  simp only [Write.apply,h i hi]

def mutable (pr : Profile) (p : Buffers) (v : Address) :=
  p.ram.Contains v ∨ (p.stackWrite pr).Contains v

theorem stack_in {v : Address} (h : (p.stackWrite pr).Contains v) :
    (p.stackRead pr).Contains v :=
  ⟨h.1,Nat.lt_of_lt_of_le h.2 (Nat.add_le_add_left (Nat.le_add_right _ _) _)⟩

theorem Geometry.protect_code (g : Geometry pr p) {v : Address} (h : (p.code pr).Contains v) :
    ¬ mutable pr p v := by
  rintro (st|sp)
  · exact g.codeApart _ (by simp) _ st h
  · exact g.codeApart _ (by simp) _ (stack_in sp) h

theorem Geometry.protect_input (g : Geometry pr p) {v : Address} (h : p.input.Contains v) :
    ¬ mutable pr p v := by
  rintro (st|sp)
  · exact g.argumentsApart _ st h
  · exact g.inputApart _ h (stack_in sp)

theorem mask_reset (v : Address) : (v &&& 2048 ≠ 0) ↔ v.getLsbD 11 = true := by
  constructor
  · intro ne
    apply Classical.byContradiction
    intro h
    apply ne
    ext i hi
    rw [BitVec.getElem_and]
    have digit : (2048 : Address)[i] = decide (i = 11) := by
      have all : ∀ j : Fin 64, (2048 : Address).getLsbD j.val = decide (j.val = 11) := by decide +kernel
      exact all ⟨i,hi⟩
    rw [digit]
    by_cases eq : i = 11
    · subst i
      have bit : v[11] = false := by change v.getLsbD 11 = false; exact Bool.eq_false_iff.mpr h
      simp [bit]
    · simp [eq]
  · intro bit eq
    have low := congrArg (fun w : Address => w.getLsbD 11) eq
    simp at low
    change v[11] = true at bit
    rw [bit] at low
    contradiction

end Quic.StreamAcked.Registered
