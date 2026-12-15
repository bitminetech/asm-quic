import Expected.QuicOnCloseLayout
import Proofs.QuicOnCloseLinked
import Proofs.QuicLookupChild

namespace Quic.OnClose
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Inputs)
variable {p : Profile} (c : Data p)
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000

theorem stride : c.d.v.stride = 2520 := by
  have h : c.d.v.stride.toNat = 2520 := c.d.layout.strideValue
  exact BitVec.eq_of_toNat_eq h

theorem resolution :
    Reference c = if c.d.v.answer = 0 then none else
      (request c.selected c.error c.now).map (fun x => (c.d.v.answer,x)) := by
  unfold Reference update Data.selected Inputs.answer Slot.result
  rw [stride]
  cases eq : Slot.resolve c.d.v.table c.d.v.count 2520 c.d.v.handle c.d.v.header with
  | none => rfl
  | some off =>
    have nonzero : off ≠ 0 := by
      rw [← stride c] at eq
      unfold Slot.resolve at eq
      split at eq
      · next yes =>
        dsimp only at eq
        split at eq
        · cases eq
          exact (Slot.candidate_address _ _ _ _ _ _ _ c.d.layout yes).1
        · cases eq
      · cases eq
    change (do let change ← request (c.fields off) c.error c.now
               return (off,change)) = if off = 0 then none else
                 (request (c.fields off) c.error c.now).map (fun x => (off,x))
    rw [if_neg nonzero]
    cases request (c.fields off) c.error c.now <;> rfl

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

theorem flagsFit (yes : c.d.v.answer ≠ 0) :
    Within c.changed c.d.b.ram ∧ c.flagAddr.toNat % 8 = 0 := by
  obtain ⟨valid,eq⟩ := live c yes
  obtain ⟨_,_,_,aligned,bound,_⟩ := Slot.candidate_address _ _ _ _ _ _ _ c.d.layout valid
  have size : c.d.v.stride.toNat = 2520 := c.d.layout.strideValue
  have ext := c.d.layout.stateExtent
  change (c.d.b.state + c.d.v.offset).toNat % 8 = 0 at aligned
  change (c.d.b.state + c.d.v.offset).toNat + c.d.v.stride.toNat ≤ _ at bound
  have addr : c.flagAddr.toNat = (c.d.b.state+c.d.v.offset).toNat + 72 := by
    unfold Data.flagAddr
    rw [eq]
    exact disp (n := 72) (by omega)
  have base := (Lookup.candidateWithin c.d valid).1
  simp only [Within,Region.Valid,Data.changed,Lookup.Buffers.ram] at base ⊢
  omega

theorem slotFit (yes : c.d.v.answer ≠ 0) : Within c.targetSlot c.d.b.ram ∧ c.conn.toNat % 8 = 0 := by
  obtain ⟨valid,eq⟩ := live c yes
  obtain ⟨_,_,_,al,bound,_⟩ := Slot.candidate_address _ _ _ _ _ _ _ c.d.layout valid
  change (c.d.b.state + c.d.v.offset).toNat % 8 = 0 at al
  change (c.d.b.state + c.d.v.offset).toNat + c.d.v.stride.toNat ≤ _ at bound
  have size : c.d.v.stride.toNat = 2520 := c.d.layout.strideValue
  have ext := c.d.layout.stateExtent
  have base := (Lookup.candidateWithin c.d valid).1
  simp only [Within,Region.Valid,Data.targetSlot,Data.conn,Lookup.Buffers.ram,eq] at base ⊢
  omega

theorem closeTarget : c.close.base = (Linked.transition p).dest + c.l.slide := by
  unfold ConnClose.Linked.Load.base
  rw [c.installation,c.closeSlide]
  cases p <;> rfl

theorem closeCall : c.close.callPC = atByte c.entry (Linked.transition p).off := by
  unfold ConnClose.Linked.Load.callPC
  rw [c.closeBranch,c.closeSlide,← c.pc,c.l.entryIdentity,c.origin]
  unfold Linked.closeSite Linked.transitionPC atByte
  dsimp only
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

end Quic.OnClose
