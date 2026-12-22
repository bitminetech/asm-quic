import Proofs.QuicNextRxKeysRISCV64Ready
noncomputable section
namespace Quic.NextRxKeys.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.NextRxKeys.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (atByte within)
variable {v : RAMMachine}



theorem heights (e : Entry p base s perm) :
    (bottom s).toNat = (stackPointer s).toNat-1824 ∧
    (low s).toNat = (stackPointer s).toNat-1712 ∧
    (tmp s).toNat = (stackPointer s).toNat-80 := by
  have := e.lower
  have sn := stackNat e
  rw [bottom,low,tmp,offset,offset_nat _ _ (by omega)]
  simp only [BitVec.toNat_sub]
  simp <;> omega

theorem room (e : Entry p base s perm) (a : Address) (w : within (low s) 1520 a) :
    within (bottom s) 1824 a := by
  obtain ⟨x,y,z⟩ := heights e
  have := e.lower
  unfold within at *
  omega

theorem First.spEq (r : First p base s u) : stackPointer u = stack s := by
  have sp : u.regs.get? .x2 = some (stack s) := r.sp
  simp [stackPointer,sp]

theorem First.linkEq (r : First p base s u) : link u = offset base 70 := by
  simp [link,r.ra]

theorem First.args (r : First p base s u) :
    Quic.ExpandLabel.RISCV64.pointers u = Quic.NextRxKeys.expand (pointers base s) (view p s).byteAt := by
  simp only [Quic.ExpandLabel.RISCV64.pointers,r.secret,r.label,r.length,r.ctx,r.cnt,r.size,r.out,
    Option.getD_some]
  rfl

theorem First.low (r : First p base s u) : Quic.ExpandLabel.RISCV64.bottom u = RISCV64.low s := by
  rw [Quic.ExpandLabel.RISCV64.bottom,r.spEq,stack,BitVec.sub_sub];rfl

theorem First.writes {i : Nat} (r : First p base s u) :
    Quic.ExpandLabel.RISCV64.writes p u i → owns p (bottom s) 1632 i ∨ owns p (tmp s) 32 i := by
  unfold Quic.ExpandLabel.RISCV64.writes
  rw [r.low,r.args]

  rintro (⟨j,hj,eq⟩|w)
  · refine .inl ⟨112+j,by omega,?_⟩
    have loc : RISCV64.low s = offset (bottom s) 112 := by
      rw [RISCV64.low,bottom,offset,BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl
    rw [loc,addOffset] at eq
    exact eq
  · exact .inr w

theorem First.entry (r : First p base s u) (e : Entry p base s perm) (g : Grants p base s perm) :
    Quic.ExpandLabel.RISCV64.Entry p (expandPC base) u perm := by
  have b := g.1 u r.frame r.spEq r.args
  have args := r.args
  refine ⟨r.pc,e.expandAlign,b.extent,b.before,b.loaded,b.code,r.init,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,
    b.unique,b.contiguous,b.controls,b.fetchRAM,b.readProfile,b.reads,b.stores,b.shaAlign,b.shaEnd,
    b.shaLoaded,b.shaSep,b.routines,b.lease,b.stackRead,b.stackWrite,b.outputWrite,b.imageRead,
    b.textExecute,b.imageReadOnly⟩
  · rw [r.spEq];exact r.sp
  · rw [args];exact r.secret
  · rw [args];exact r.label
  · rw [args];exact r.length
  · rw [args];exact r.ctx
  · rw [args];exact r.cnt
  · rw [args];exact r.size
  · rw [args];exact r.out
  · rw [r.spEq,stackNat e];have := e.lower;have := e.spAligned;omega
  · rw [r.spEq,stackNat e];have := e.lower;omega
  · have := e.extent
    rw [r.linkEq,offset,offset_nat _ _ (by omega)]
    have := e.aligned;omega

  · rw [r.low,args]
    apply e.inputs.first (room e)
    obtain ⟨x,y,z⟩ := heights e
    have := e.lower
    change Quic.ExpandLabel.Span (RISCV64.low s) 1520 (tmp s) 32
    refine ⟨by omega,?_⟩
    unfold within
    intros
    omega

theorem First.visible {x z : RAMMachine} (r : First p base s u) (q : First p base x z)
    (pub : Public p s x) : Quic.ExpandLabel.RISCV64.Public p u z := by
  obtain ⟨sp,c,_,val⟩ := pub
  have value : role (pointers base s) (view p s).byteAt = role (pointers base x) (view p x).byteAt := val
  unfold Quic.ExpandLabel.RISCV64.Public
  rw [r.spEq,q.spEq,r.linkEq,q.linkEq,r.args,q.args]
  unfold Quic.NextRxKeys.expand source
  rw [value]
  simp only [pointers,tmp,stack,sp,c,and_self]

theorem First.finish (r : First p base s t) (e : Entry p base s perm)
    (init : Native.Initialized v) {log} (run : Quic.ExpandLabel.RISCV64.RunTo p (expandPC base) t v perm log) :
    Middle p base s v := by
  obtain ⟨_,_,_,_,_,_,⟨pc,sp,regs,_,frame,post⟩,_⟩ := run
  have recent : Frame t v (fun i => owns p (bottom s) 1632 i ∨ owns p (tmp s) 32 i) :=
    frame_weaken frame (fun _ => r.writes)
  rw [r.low,r.args] at post
  refine ⟨⟨sp.trans r.sp,(regs 2 (by decide)).trans r.owner,init,?_⟩,
    ⟨pc.trans (congrArg some r.linkEq),frame_trans r.frame (frame_weaken recent ?_)⟩,
    Quic.NextRxKeys.stage e.inputs e.update r.outside (room e) post⟩
  · intro i hi
    refine Eq.trans ?_ (r.slots i hi)
    apply mapped_agrees
    intro j hj
    rw [slot,addOffset]
    exact unchanged recent p _ (fun w => w.elim (fun a => e.expandSep _ (by omega) (.inl a))
      (e.tmpSep _ (by omega)))
  · rintro i (w|⟨j,hj,eq⟩)
    · exact .inr (.inl w)
    · refine .inl ⟨112+j,by omega,?_⟩
      rw [tmp,addOffset] at eq
      exact eq

theorem firstPair {x y : RAMMachine} {rights : Native.Rights}
    (e : Entry p base s perm) (f : Entry p base x rights)
    (g : Grants p base s perm) (j : Grants p base x rights) (pub : Public p s x)
    (r : First p base s t) (q : First p base x y) :
    ∃ log u v, Update p base t u perm log ∧ Update p base y v rights log ∧
      Middle p base s u ∧ Middle p base x v := by
  have l := r.entry e g
  have m := q.entry f j
  obtain ⟨log,⟨u,w,wi⟩,⟨v,z,zi⟩⟩ := Quic.ExpandLabel.RISCV64.equalInitialized p
    (expandPC base) t y perm rights l m (r.visible q pub)
  exact ⟨log,u,v,⟨l,w⟩,⟨m,z⟩,r.finish e wi w,q.finish f zi z⟩


end Quic.NextRxKeys.RISCV64
