import Proofs.QuicConnDeadlineGeometry

namespace Quic.ConnDeadline
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile)
open Quic.Lookup (atByte Within member)
open Quic.HeapAlloc.Registered (inside)
variable {p : Profile} {d : Data p}

theorem internal {r : Region} {v : Address} {n : Nat} (ok : r.Valid) (h : inside r v n) :
    Within ⟨v,n⟩ r := ⟨Nat.le_trans h.2 ok,h⟩

theorem selfInside (r : Region) : inside r r.base r.size := ⟨Nat.le_refl _,Nat.le_refl _⟩

namespace Loans
variable (h : Loans d)
include h

theorem protectedCode {i j : Nat} (hi : i < d.child.size) (hj : j < 8) :
    atByte d.target i ≠ atByte d.wake j := by
  have text := h.text d.child (by simp [Data.texts])
  intro eq
  exact text.2.2.1 _ (member h.wake hj) (eq ▸ (show d.child.Contains (atByte d.target i) from member text.1 hi))

theorem outOfStack {i : Nat} (hi : i < d.stack.size) :
    ¬ d.output.Contains (atByte d.base i) :=
  fun hit => h.output d.stack (by simp [Data.inputs]) _ hit (member h.stackOk hi)

theorem candidateRead (j : Fin 8) {i : Nat} (hi : i < 8) :
    d.w.readable (atByte (d.candidate p j) i) := by
  have r := (h.candidate j).2.2.1
  rcases r with conn | node | stack
  · exact (h.reads d.connection (by simp [Data.inputs]) _
      ((internal h.conn conn).sub (member (h.candidate j).2.1 hi))).1
  · exact (h.reads d.header (by simp [Data.inputs]) _
      ((internal h.node node).sub (member (h.candidate j).2.1 hi))).1
  · exact (h.reads d.stack (by simp [Data.inputs]) _
      ((internal h.stackOk stack).sub (member (h.candidate j).2.1 hi))).1

theorem exec {r : Region} (m : r ∈ d.texts) {a : Address} (hit : r.Contains a) :
    d.w.executable a := (h.text _ m).2.2.2.2.2 _ hit

theorem linkExec (j : Fin 8) : ∀ i, i < (window p j).length →
    d.w.executable (atByte (d.ch j).actualCall i) :=
  fun _ hi => h.exec (r := d.code) (by simp [Data.texts])
    ((h.edge j).sub (member (h.edge j).1 hi))

theorem childValid : d.child.Valid := (h.text _ (by simp [Data.texts])).1

theorem codeValid : d.code.Valid := (h.text _ (by simp [Data.texts])).1

theorem returnSite (j : Fin 8) : d.code.Contains (d.resume p j) := by
  have len : ∀ i, p.callLength < (window p i).length := by cases p <;> decide +kernel
  unfold Args.resume
  rw [← nestedCall]
  exact (h.edge j).sub (member (h.edge j).1 (len _))

end Loans
end Quic.ConnDeadline
