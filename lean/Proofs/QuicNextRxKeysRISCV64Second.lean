import Proofs.QuicNextRxKeysRISCV64First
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



theorem Second.spEq (r : Second p base s u) : stackPointer u = stack s := by
  have sp : u.regs.get? .x2 = some (stack s) := r.sp
  simp [stackPointer,sp]

theorem Second.linkEq (r : Second p base s u) : link u = offset base 80 := by
  simp [link,r.ra]


theorem Second.params (r : Second p base s t) :
    Quic.DeriveKeys.RISCV64.pointers (childPC base) t = derive (pointers base s) := by
  simp only [Quic.DeriveKeys.RISCV64.pointers,Quic.DeriveKeys.RISCV64.srcPtr,
    Quic.DeriveKeys.RISCV64.dstPtr,r.secret,r.out,Option.getD_some]
  rfl

theorem Second.low (r : Second p base s t) : Quic.DeriveKeys.RISCV64.bottom t = bottom s := by
  rw [Quic.DeriveKeys.RISCV64.bottom,r.spEq,stack,BitVec.sub_sub];rfl

theorem Second.dst (r : Second p base s t) :
    Quic.DeriveKeys.RISCV64.dstPtr t = dstAt s :=
  congrArg Quic.DeriveKeys.Args.dst r.params

theorem Second.writes {i : Nat} (r : Second p base s t) :
    Quic.DeriveKeys.RISCV64.writes p t i → extra p s i := by
  unfold Quic.DeriveKeys.RISCV64.writes Quic.DeriveKeys.RISCV64.outer Quic.DeriveKeys.RISCV64.extra
  rw [r.low,r.dst]
  rintro (⟨j,hj,eq⟩|⟨j,hj,eq⟩|⟨j,hj,eq⟩)
  · refine .inl ⟨1520+j,by omega,?_⟩
    have slot : Quic.DeriveKeys.RISCV64.stack t = offset (bottom s) 1520 := by
      rw [Quic.DeriveKeys.RISCV64.stack,r.spEq,stack,bottom,offset,BitVec.sub_sub,
        BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,BitVec.add_assoc];rfl
    rw [slot,addOffset] at eq
    exact eq
  · exact .inl ⟨j,by omega,eq⟩

  · exact .inr ⟨j,hj,eq⟩

theorem Second.entry (r : Second p base s t) (e : Entry p base s perm)
    (g : Grants p base s perm) :
    Quic.DeriveKeys.RISCV64.Entry p (childPC base) t perm ∧
    Quic.DeriveKeys.RISCV64.Grants p (childPC base) t perm := by
  obtain ⟨b,grant⟩ := g.2 t r.frame r.spEq r.params
  refine ⟨⟨r.pc,e.childAlign,b.extent,b.loaded,b.code,r.init,?_,?_,?_,?_,?_,b.unique,
    b.contiguous,b.controls,b.fetchRAM,b.readProfile,b.reads,b.stores,?_,?_,b.expandAlign,
    b.expandSep,b.stackAlias⟩,grant⟩
  · rw [r.spEq];exact r.sp
  · rw [r.dst];exact e.padding
  · rw [r.spEq,stackNat e];have := e.lower;have := e.spAligned;omega
  · rw [r.spEq,stackNat e];have := e.lower;omega
  · have := e.extent
    rw [r.linkEq,offset,offset_nat _ _ (by omega)]
    have := e.aligned;omega

  · rw [r.low,r.params]
    apply e.inputs.second (by decide)
    obtain ⟨x,y,z⟩ := heights e
    have := e.lower
    change Quic.ExpandLabel.Span (bottom s) 1632 (tmp s) 32
    refine ⟨by omega,?_⟩
    unfold within
    intros
    omega
  · rw [r.params]
    refine Eq.trans ?_ e.labels
    apply Quic.ExpandLabel.collect_eq
    intro i hi
    exact r.progress.frame _ (e.inputs.labels.away hi)

theorem Second.visible {x y : RAMMachine} (r : Second p base s t)
    (q : Second p base x y) (pub : Public p s x) : Quic.DeriveKeys.RISCV64.Public t y := by
  obtain ⟨sp,c,_,_⟩ := pub
  have same : pointers base s = pointers base x := by simp only [pointers,tmp,stack,sp,c]
  have eq := r.params.trans ((congrArg derive same).trans q.params.symm)
  refine ⟨?_,congrArg Quic.DeriveKeys.Args.secret eq,congrArg Quic.DeriveKeys.Args.dst eq,
    r.linkEq.trans q.linkEq.symm⟩
  rw [r.spEq,q.spEq,stack,stack,sp]

theorem Second.finish (r : Second p base s t) (e : Entry p base s perm)
    (init : Native.Initialized v) {log}
    (run : Quic.DeriveKeys.RISCV64.RunTo p (childPC base) t v perm log) :
    Returned p base s v := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,pc,sp,regs,ret,post,frame⟩ := run
  have recent : Frame t v (extra p s) := frame_weaken frame (fun _ => r.writes)
  rw [r.low,r.params] at post
  rw [r.dst] at ret
  refine ⟨⟨sp.trans r.sp,(regs 2 (by decide)).trans r.owner,
    init,?_⟩,
    ⟨pc.trans (congrArg some r.linkEq),frame_trans r.frame
      (frame_weaken recent (fun _ w => .inr w))⟩,ret,r.progress.keys (by decide) post⟩
  intro i hi
  refine Eq.trans ?_ (r.slots i hi)
  apply mapped_agrees
  intro j hj
  rw [slot,addOffset]
  exact unchanged recent p _ (e.expandSep _ (by omega))

theorem secondPair {x y : RAMMachine} {rights : Native.Rights}
    (e : Entry p base s perm) (f : Entry p base x rights)
    (g : Grants p base s perm) (j : Grants p base x rights) (pub : Public p s x)
    (r : Second p base s t) (q : Second p base x y) :
    ∃ log u v, Call p base t u perm log ∧ Call p base y v rights log ∧
      Returned p base s u ∧ Returned p base x v := by
  have l := r.entry e g
  have m := q.entry f j
  obtain ⟨log,⟨u,w,wi⟩,⟨v,z,zi⟩⟩ := Quic.DeriveKeys.RISCV64.equalSustained
    (childPC base) p t y perm rights l m (r.visible q pub)
  exact ⟨log,u,v,⟨l,w⟩,⟨m,z⟩,r.finish e wi w,q.finish f zi z⟩


end Quic.NextRxKeys.RISCV64
