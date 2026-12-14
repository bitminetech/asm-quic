import Expected.QuicSlotBaseline
import Proofs.QuicSlotCall
import Proofs.QuicSlotArithmetic

namespace Quic.Slot.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile LoadPreserved)

theorem Agrees.offset {v w : Inputs} (h : Agrees v w) : v.offset = w.offset := by
  unfold Inputs.offset
  rw [h.table,h.stride,h.handle]

theorem Agrees.valid {v w : Inputs} (h : Agrees v w) : v.valid ↔ w.valid := by
  unfold Inputs.valid
  rw [h.count,h.handle]

theorem Agrees.current {v w : Inputs} (h : Agrees v w) (a : v.valid) : v.current ↔ w.current := by
  unfold Inputs.current
  rw [h.gen a,h.handle]

theorem Agrees.empty {v w : Inputs} (h : Agrees v w) (a : v.valid) (b : v.current) :
    v.empty ↔ w.empty := by
  unfold Inputs.empty
  rw [h.flag a b]

private theorem answerByCase (v : Inputs) :
    v.answer = (if index v.handle < v.count.toNat then
      if (v.header v.offset).generation = generation v.handle ∧ (v.header v.offset).inUse ≠ 0
      then v.offset else 0 else 0) := by
  unfold Inputs.answer result resolve
  simp only [Inputs.offset]
  split <;> first | rfl | split <;> rfl

theorem Agrees.answer {v w : Inputs} (h : Agrees v w) : v.answer = w.answer := by
  rw [answerByCase,answerByCase]
  by_cases a : v.valid
  · have aw := h.valid.mp a
    unfold Inputs.valid at a aw
    rw [if_pos a,if_pos aw]
    by_cases b : v.current
    · rw [h.flag a b,h.gen a,h.handle,h.offset]
    · have c := mt (h.current a).mpr b
      unfold Inputs.current at b c
      simp [b,c]
  · have aw := mt h.valid.mpr a
    unfold Inputs.valid at a aw
    rw [if_neg a,if_neg aw]

theorem baseline {p : Profile} (m : Machine p)
    (runs : ∀ l k n s, Entered m l k n s → ∃ a t, m.runs l s a t)
    (post : All m fun l s n a t => m.status t = some 0 ∧ m.returned s t ∧ m.bytes s t ∧
      FetchBounds p l.actualEntry a ∧ m.regions s n a)
    (paired : Traces m) (integration : m.integration) : Equal (requirements m) := by
  have load : LoadPreserved p := by
    intro l
    rw [l.callIdentity,l.entryIdentity,BitVec.add_assoc,BitVec.add_comm l.slide,
      ← BitVec.add_assoc,l.linkedTarget]
  have sites : SitesSafe p := by unfold SitesSafe; cases p <;> decide +kernel
  have status : Status m := fun l k n s a t e r => (post l k n s a t e r).1
  have bytes : Output m := fun l k n s a t e r => (post l k n s a t e r).2.2.1
  have frame : PureReturn m := fun l k n s a t e r =>
    ⟨(post l k n s a t e r).2.1, bytes l k n s a t e r⟩
  have safe : Safety m := ⟨sites, fun l k n s a t e r =>
    ⟨(post l k n s a t e r).2.2.2.1, (post l k n s a t e r).2.2.2.2,bytes l k n s a t e r⟩⟩
  have term : Terminates m := by
    refine ⟨runs,?_⟩
    intro l k n s a t e r
    obtain ⟨offsets,b,eq⟩ := (post l k n s a t e r).2.2.2.1
    have len := congrArg List.length eq
    simp only [List.length_map] at len
    exact len.symm ▸ b.1
  have independent : Independent m := fun _ _ _ _ _ _ _ _ _ _ _ _ same _ _ => same.answer
  have timing : Timing m := by
    intro l k n s a t r b u es er ptr same x y cost
    rw [paired l k n s a t r b u es er ptr same x y]
  have pureFrame := And.intro frame safe
  exact ⟨status,status,⟨bytes,candidate_address⟩,⟨independent,bytes⟩,⟨status,frame⟩,
    ⟨status,bytes⟩,safe,⟨safe,pureFrame⟩,⟨term,pureFrame⟩,pureFrame,pureFrame,pureFrame,
    pureFrame,pureFrame,⟨⟨load,roster,continued⟩,frame,integration⟩,⟨safe,pureFrame⟩,pureFrame,
    term,⟨term,pureFrame⟩,⟨independent,bytes,status⟩,paired,paired,timing,⟨independent,bytes,status⟩,
    timing,pureFrame,⟨⟨status,frame⟩,pureFrame⟩,pureFrame,pureFrame⟩

end Quic.Slot.Registered
