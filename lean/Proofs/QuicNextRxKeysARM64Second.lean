import Proofs.QuicNextRxKeysARM64First
namespace Quic.NextRxKeys.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash (offset addOffset)
open Quic.HkdfExtract (within atByte)
open Quic.TPWrite.ARM64.Access (Retained)
open Quic.ExpandLabel.ARM64 (OS Readable)

set_option maxRecDepth 25000
set_option maxHeartbeats 2800000
variable {base a p : Address} {s t u v : State} {os : OS}


theorem Second.low (r : Second base s t) : Quic.DeriveKeys.ARM64.bottom t = bottom s := by
  rw [Quic.DeriveKeys.ARM64.bottom,r.sp,inner,BitVec.sub_sub];rfl

theorem Second.addr (r : Second base s t) :
    reg t 1 = dst (pointers base s) := congrArg Quic.DeriveKeys.Args.dst r.params

theorem Second.apart (r : Second base s t) (e : Entry base s) (h : clear s a) :
    Quic.DeriveKeys.ARM64.clear t a := by
  refine ⟨?_,?_⟩
  · have f := h.1
    unfold Quic.DeriveKeys.ARM64.free
    unfold free at f
    rw [r.sp,innerNat e]
    have := e.room
    omega
  · change ¬within (reg t 1) 48 a
    rw [r.addr]
    exact h.2

theorem Second.entry (r : Second base s t) (e : Entry base s) (g : Grants os base s) :
    Quic.DeriveKeys.ARM64.Entry (childPC base) t ∧ Quic.DeriveKeys.ARM64.Grants os (childPC base) t := by
  obtain ⟨code,rd,wr,pad,rest⟩ := g.loaded t r.keep.perm r.cells r.sp r.params
  refine ⟨⟨r.pc,r.live,?_,?_,g.codeEnd,code,fun i hi => r.apart e (g.codeFree _ hi),
    rd,wr,?_,?_,pad⟩,rest⟩
  · simpa [State.spAligned,r.sp] using innerAligned e
  · rw [r.sp,innerNat e];have := e.room;omega
  · rw [r.low,r.params]
    have scratch := tmpSpan e 1504 (by decide)
    rw [show inner s - BitVec.ofNat 64 1504 = bottom s by rw [inner,BitVec.sub_sub];rfl] at scratch
    exact e.inputs.second (by decide) scratch
  · rw [r.params]
    refine Eq.trans ?_ e.labels
    apply Quic.ExpandLabel.collect_eq
    intro i hi
    exact r.stage.frame _ (e.inputs.labels.away hi)

theorem Second.visible {x y : State} (r : Second base s t) (q : Second base x y)
    (pub : Public s x) : Quic.DeriveKeys.ARM64.Public t y := by
  have same : pointers base s = pointers base x := by simp only [pointers,inner,pub.1,pub.2.1]
  have eq := r.params.trans ((congrArg derive same).trans q.params.symm)
  refine ⟨?_,congrArg Quic.DeriveKeys.Args.secret eq,congrArg Quic.DeriveKeys.Args.dst eq,
    r.link.trans q.link.symm⟩
  rw [r.sp,q.sp,inner,inner,pub.1]

theorem Second.finish (r : Second base s t) (e : Entry base s) {log}
    (run : Quic.DeriveKeys.ARM64.RunTo os (childPC base) t u log)
    (keep : Retained t.mem u.mem)
    (cells : ∀ a, Quic.DeriveKeys.ARM64.clear t a → u.mem.cells a = t.mem.cells a) :
    Returned base s u := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,live,pc,sp,ret,regs,post⟩ := run
  change reg u 0 = reg t 1 + 48 at ret
  rw [r.addr] at ret
  rw [r.low,r.params] at post
  have owner : reg u 19 = reg t 19 := regs 0
  refine ⟨⟨sp.trans r.sp,live,owner.trans r.owner,r.keep.trans keep,?_,?_⟩,
    pc.trans r.link,?_,r.stage.keys (by decide) post⟩
  · intro i hi
    let a := offset (stack s) i
    have pos : a.toNat = s.sp.toNat-96+i := slotNat e hi
    have room := e.room
    have safe : Quic.DeriveKeys.ARM64.clear t a := by
      unfold Quic.DeriveKeys.ARM64.clear Quic.DeriveKeys.ARM64.free
      rw [r.sp,innerNat e,show Quic.DeriveKeys.ARM64.reg t 1 = _ from r.addr]
      refine ⟨.inr (by omega),?_⟩
      intro bad
      exact e.inputs.output.apart a bad (by
        unfold within
        rw [bottomNat e]
        omega)
    exact (cells _ safe).trans (r.slots i hi)
  · intro a ha
    exact (cells _ (r.apart e ha)).trans (r.cells a ha)
  · rw [ret,dst,BitVec.add_assoc];rfl

theorem secondPairCall {x y : State} (e : Entry base s) (f : Entry base x)
    (g : Grants os base s) (j : Grants os base x) (pub : Public s x)
    (r : Second base s t) (q : Second base x y) :
    ∃ log u v, Call os base t u log ∧ Call os base y v log ∧ Returned base s u ∧ Returned base x v := by
  have l := r.entry e g
  have m := q.entry f j
  obtain ⟨log,⟨u,w,wi,wc⟩,⟨v,z,zi,zc⟩⟩ :=
    Quic.DeriveKeys.ARM64.equalSustained os (childPC base) t y l m (r.visible q pub)
  exact ⟨log,u,v,⟨l,w⟩,⟨m,z⟩,r.finish e w wi wc,q.finish f z zi zc⟩

end Quic.NextRxKeys.ARM64
