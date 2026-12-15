import Expected.QuicLookupLayout
import Proofs.QuicLookupEdges
import Proofs.QuicSlotBaseline

namespace Quic.Lookup
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.Slot (TableKind)
open Quic.Slot.Registered (Inputs Pointers)
set_option maxHeartbeats 900000
set_option maxRecDepth 16000

def Within (a b : Region) := a.Valid ∧ b.base.toNat ≤ a.base.toNat ∧
    a.base.toNat + a.size ≤ b.base.toNat + b.size

theorem Within.sub {a b : Region} (h : Within a b) {x} (inside : a.Contains x) : b.Contains x := by
  unfold Within at h
  unfold Region.Contains at *
  omega

theorem disp {base : Address} {n : Nat} (h : base.toNat+n < 2^64) :
    (atByte base n).toNat = base.toNat+n := by
  simp [atByte, Nat.mod_eq_of_lt (show n < 2^64 by omega), Nat.mod_eq_of_lt h]

variable {p : Profile} {k : TableKind} (d : Data p k)

theorem Data.tableWord : Within ⟨d.b.table k,8⟩ d.b.ram ∧ (d.b.table k).toNat % 8 = 0 := by
  have a := d.layout.stateAligned
  have b := d.layout.stateExtent
  have c := d.layout.tablePosition
  have f := d.layout.tableExtent
  have h : k.tableField ≤ 928 ∧ k.tableField % 8 = 0 := by cases k <;> decide
  simp only [Within, Region.Valid, Buffers.ram, Buffers.table, disp (show d.b.state.toNat + k.tableField < 2^64 by omega)]
  omega

theorem Data.countWord : Within ⟨d.b.count k,8⟩ d.b.ram ∧ (d.b.count k).toNat % 8 = 0 := by
  have a := d.layout.stateAligned
  have b := d.layout.stateExtent
  have c := d.layout.tablePosition
  have f := d.layout.tableExtent
  have h : k.countField ≤ 936 ∧ k.countField % 8 = 0 := by cases k <;> decide
  simp only [Within, Region.Valid, Buffers.ram, Buffers.count, disp (show d.b.state.toNat + k.countField < 2^64 by omega)]
  omega

theorem Data.childFrame : Within ⟨d.b.fp p,frameLen p⟩ (d.b.stack p) := by
  have a := d.valid.sp
  simp only [Buffers.fp, Within, Region.Valid, Buffers.stack, owned] at *
  rw [disp (by omega)]
  omega

theorem Data.strideWord : Within ⟨d.b.stride p,8⟩ (d.b.frame p) ∧ (d.b.stride p).toNat % 8 = 0 := by
  have a := d.valid.sp
  have b := d.valid.aligned.2.2
  have h : (Slot.Registered.Frame.forProfile p).stride + 8 ≤ frameLen p ∧
      (Slot.Registered.Frame.forProfile p).stride % 8 = 0 ∧ p.stack % 8 = 0 := by cases p <;> decide
  simp only [Buffers.stride,Buffers.fp,Within,Region.Valid,Buffers.frame,owned] at *
  have fp := disp (show d.b.low.toNat + p.stack < 2^64 by omega)
  rw [disp (by rw [fp];omega),fp]
  omega

theorem Data.branchPC : d.ch.actualCall = d.b.branch p k := by
  rw [d.ch.callIdentity, d.nested, d.slide, Buffers.branch, ← d.pc, d.l.entryIdentity, d.origin]
  unfold Linked.childPC atByte
  rw [BitVec.add_assoc,BitVec.add_comm _ d.l.slide,← BitVec.add_assoc]


theorem Data.frameIn : Within (d.b.frame p) (d.b.stack p) := by
  have := d.valid.sp
  simp only [Within, Region.Valid, Buffers.frame, Buffers.stack]
  omega

theorem Data.slotLoans : Slot.Registered.Loans p d.ch k d.b.size (d.b.ptrs p k) d.v := by
  have out := d.valid.writeSep
  have code := d.valid.code (d.b.callee p) (by simp)
  have tab := d.tableWord
  have cnt := d.countWord
  have str := d.strideWord
  have stack := d.frameIn
  have sv : (d.b.frame p).Valid := stack.1
  have han : (Region.mk d.b.handle 8).Valid ∧ d.b.handle.toNat % 8 = 0 :=
    ⟨d.valid.handle,d.valid.aligned.1⟩
  have dst : (Region.mk d.b.output 8).Valid ∧ d.b.output.toNat % 8 = 0 :=
    ⟨d.valid.output,d.valid.aligned.2.1⟩
  refine ⟨d.layout,?_,sv,d.valid.aligned.2.2,?_,?_,?_,?_,out.1,?_⟩
  · rw [d.target]
    exact code.1
  · exact fun x h => d.valid.stackData.1 x (stack.sub h)
  · intro x h hx
    apply out.2.2 x h
    change (Region.mk d.b.low p.stack).Contains x at hx
    simp only [Buffers.stack,Region.Contains] at hx ⊢
    omega
  · intro x hx
    simp only [Buffers.ptrs,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl|rfl
    · exact ⟨tab.1.1,tab.2⟩
    · exact ⟨cnt.1.1,cnt.2⟩
    · exact ⟨str.1.1,str.2⟩
    · exact han
    · exact dst
  · intro x hx
    simp only [Buffers.ptrs,List.mem_cons,List.not_mem_nil,or_false] at hx
    rcases hx with rfl|rfl|rfl|rfl
    · exact fun a h j => out.1 a h (tab.1.sub j)
    · exact fun a h j => out.1 a h (cnt.1.sub j)
    · exact fun a h j => out.2.2 a h (stack.sub (str.1.sub j))
    · exact out.2.1
  · rw [d.target]
    exact code.2.2.2.1

theorem Data.imageIn :
    Within ⟨d.b.entry,(Linked.image p k).length⟩ (d.b.code p k) := by
  have h := (d.valid.code (d.b.code p k) (by simp)).1
  simp only [Within,Region.Valid,Buffers.code,Linked.text,List.length_append] at *
  omega

theorem Data.linked (m : Address → BitVec 8) (exec : Address → Nat → Prop)
    (loaded : Holds m d.b.entry (Linked.image p k))
    (perm : exec d.b.entry (Linked.image p k).length) :
    Slot.Registered.LinkedCall p d.ch m exec k d.b.state (d.b.fp p)
      (d.b.table k) (d.b.count k) (d.b.stride p) d.b.handle d.b.output := by
  have r := Linked.registered p k
  refine ⟨d.callee,rfl,rfl,rfl,?_,?_,Linked.site p k,r.2.1,r.2.2.1,
    d.nested.trans r.2.2.2,?_⟩
  · exact fun x h j => d.valid.stackData.2 x (d.childFrame.sub j) h
  · exact fun x h j => d.valid.writeSep.2.2 x h (d.childFrame.sub j)
  · have len : (Linked.site p k).setup.length = (Linked.branch p k).off := by
      cases p <;> cases k <;> rfl
    have st : d.ch.actualCall - BitVec.ofNat 64 (Linked.site p k).setup.length = d.b.entry := by
      rw [len,d.branchPC,Buffers.branch,atByte,BitVec.add_sub_cancel]
    dsimp only
    rw [st]
    exact ⟨d.imageIn.1,perm,fun x h j =>
      (d.valid.code (d.b.code p k) (by simp)).2.2.2.1 x h (d.imageIn.sub j),loaded⟩

end Quic.Lookup
