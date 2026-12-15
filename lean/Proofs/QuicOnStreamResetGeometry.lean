import Expected.QuicOnStreamResetLayout
import Proofs.QuicOnStreamResetLinked
import Proofs.QuicLookupChild

namespace Quic.OnStreamReset
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Inputs)
variable {p : Profile} (c : Data p)
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

theorem stride : c.d.v.stride = 352 := by
  have h : c.d.v.stride.toNat = 352 := c.d.layout.strideValue
  exact BitVec.eq_of_toNat_eq h

theorem resolution :
    selected c.d.v.table c.d.v.count c.d.v.handle c.d.v.header = c.d.v.answer := by
  unfold selected Inputs.answer
  rw [stride]

theorem live (yes : c.d.v.answer ≠ 0) :
    c.d.v.valid ∧ c.d.v.answer = c.d.v.offset := by
  unfold Inputs.answer Slot.result Slot.resolve at yes ⊢
  split
  · next valid =>
    dsimp only at yes ⊢
    split
    · exact ⟨valid,rfl⟩
    · next bad => rw [if_pos valid,if_neg bad] at yes;exact False.elim (yes rfl)
  · exact False.elim (by apply yes;split <;> first | contradiction | rfl)

theorem resetCall : c.reset.actualCall = atByte c.entry (Linked.cleanup p).off := by
  rw [c.reset.callIdentity,c.resetCall,c.resetSlide,← c.pc,c.l.entryIdentity,c.origin]
  unfold Linked.resetPC atByte
  rw [BitVec.add_assoc,BitVec.add_comm _ c.l.slide,← BitVec.add_assoc]

theorem nestedCall : c.d.l.actualCall = atByte c.entry (Linked.branch p).off := by
  rw [c.d.l.callIdentity,c.nested,c.slide,← c.pc,c.l.entryIdentity,c.origin]
  unfold Linked.childPC atByte
  rw [BitVec.add_assoc,BitVec.add_comm _ c.l.slide,← BitVec.add_assoc]

theorem childReturn :
    c.d.b.ret = atByte (atByte c.entry (Linked.branch p).off) p.callLength := by
  rw [c.d.resume,nestedCall]

theorem childStart : (c.d.b.incoming p c.d.e).base = c.entry := by
  have width : (Linked.edge p).prefixBytes.length = (Linked.branch p).off := by cases p <;> rfl
  simp only [Lookup.Buffers.incoming,c.site,childReturn,atByte,width,BitVec.add_sub_cancel]

theorem childImage (m : Address → BitVec 8) (h : Loaded c m) :
    Lookup.Loaded c.d m := by
  refine ⟨?_,h.child,h.slot⟩
  rw [childStart,c.site]
  have pre : (Linked.text p).take (Linked.edge p).window.length = (Linked.edge p).window := by
    cases p <;> decide +kernel
  intro i hi
  have hit := hi
  conv at hit => rhs;rw [← pre]
  simp only [List.length_take] at hit
  have e := h.code i (by omega)
  exact e.trans (congrArg UInt8.toBitVec (by
    have same : ((Linked.text p).take (Linked.edge p).window.length)[i]'(by
        simp only [List.length_take];omega) = (Linked.text p)[i]'(by omega) :=
      List.getElem_take
    have eq := congrArg (fun xs : List UInt8 => xs[i]?) pre
    dsimp only at eq
    rw [List.getElem?_eq_getElem (by simp only [List.length_take];omega),
      List.getElem?_eq_getElem hi,same] at eq
    exact Option.some.inj eq))

end Quic.OnStreamReset
