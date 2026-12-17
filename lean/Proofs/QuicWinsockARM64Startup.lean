import Proofs.QuicWinsockARM64Restore

namespace Quic.Winsock.ARM64
open Quic.Baseline
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.Put24.Contract (Load)
open Arm64

set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

variable {l : Load .windowsArm} {k : Service} {p : Key} {s t u : State} {es : List Event}

theorem startupFinishFullFrame (e : Loaded .startup l p s) {c : BitVec 32} {v : State}
    (reply : Reply .startup p (startupEntry s) c v) :
    ∃ t, Segment (engine .startup p) p v (tailPlan p .arm .startup) t ∧
      (model .startup).Post p s c t ∧
      (∀ a n, s.mem.canRead a n = true → t.mem.canRead a n = true) := by
  let f := p.frame .arm .startup
  have ready := startupReady e
  have fm := MemoryFrame.trans (startupMemory e) (replyFrame reply)
  let t1 := startup9 v
  let t2 := startup10 t1
  let t3 := startup11 t2
  let t4 := startup12 t3

  have start : v.pc = plus p.entry 24 := reply.pc.trans ready.2.2.2.1
  have top : v.sp+416 = p.sp-16 := by
    rw [reply.sp,ready.2.1];change p.sp-432+416 = p.sp-16;bv_omega
  have restoreSp : t2.sp = p.sp-16 := top
  obtain ⟨al,g1,g2⟩ := reloadGrants (t := t2) e fm restoreSp
  obtain ⟨fp,lr⟩ := spilled e
  obtain ⟨keepfp,keeplr⟩ := savedPair e.geometry (replyArea reply) fp lr
  rw [← top] at keepfp keeplr
  have donePC : t4.pc = p.ret := keeplr
  refine ⟨t4,?path,⟨donePC,⟨reply.live,donePC.trans e.ret.symm,?_,funext fm.perm,
    startupKeep reply keepfp⟩,?_,rfl,fm.outside⟩,fm.readable⟩
  rotate_left
  · change v.sp+416+16 = s.sp
    rw [top,e.sp];bv_omega
  · change ((reg v 0).setWidth 32).setWidth 64 = c.zeroExtend 64
    rw [reply.result]
  have pc0 : v.pc = plus p.entry 24 := by
    exact start
  have ev0 : observe v (.logicalShift .W32 .ORR (.gpr 0) .xzr (.gpr 0) .LSL 0) = ⟨plus p.entry 24,4,[]⟩ := by
    simp only [observe,pc0]
  have pc1 : t1.pc = plus p.entry 28 := by
    change v.pc+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 (.addSubImm .W64 .ADD .sp .sp 416 false) = ⟨plus p.entry 28,4,[]⟩ := by
    simp only [observe,pc1]
  have pc2 : t2.pc = plus p.entry 32 := by
    change t1.pc+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 16)) = ⟨plus p.entry 32,4,[(.read,p.sp - 16,16)]⟩ := by
    simp [observe,State.readReg64,pc2,BitVec.sub_eq_add_neg,restoreSp]
  have pc3 : t3.pc = plus p.entry 36 := by
    change t2.pc+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 (.ret (.gpr 30)) = ⟨plus p.entry 36,4,[]⟩ := by
    simp only [observe,pc3]
  simp only [tailPlan]
  refine congrStep (bodyStep (t := v) e fm ⟨6,by decide⟩
    (.logicalShift .W32 .ORR (.gpr 0) .xzr (.gpr 0) .LSL 0) (by rfl) pc0 reply.live ?_) ev0
  rw [startup9_eq _ v]
  refine congrStep (bodyStep (t := t1) e fm ⟨7,by decide⟩
    (.addSubImm .W64 .ADD .sp .sp 416 false) (by rfl) pc1 reply.live ?_) ev1
  rw [startup10_eq _ t1]
  refine congrStep (bodyStep (t := t2) e fm ⟨8,by decide⟩
    (.ldp .W64 false (.gpr 29) (.gpr 30) (.PostIndex .sp 16)) (by rfl) pc2 reply.live ?_) ev2
  rw [startup11_eq _ t2 al g1 g2]
  refine congrStep (bodyStep (t := t3) e fm ⟨9,by decide⟩
    (.ret (.gpr 30)) (by rfl) pc3 reply.live ?_) ev3
  rw [startup12_eq _ t3]
  exact .stop _ (.inr donePC)

theorem startupFinish (e : Loaded .startup l p s) {c : BitVec 32} {v : State}
    (reply : Reply .startup p (startupEntry s) c v) :
    ∃ t, Segment (engine .startup p) p v (tailPlan p .arm .startup) t ∧
      (model .startup).Post p s c t := by
  obtain ⟨t,path,out,_⟩ := startupFinishFullFrame e reply
  exact ⟨t,path,out⟩

theorem startup_verified : (model .startup).Verified := by
  intro l p s load
  have e : Loaded .startup l p s := load
  obtain ⟨head,api⟩ := startupHead e
  refine ⟨⟨e.geometry,e.geometry.safe,plan_length p .arm .startup⟩,startupEntry s,
    head,api,startupReady e,rfl,fun code _ => possible _ code,?_⟩
  intro code _ v reply
  exact startupFinish e reply

theorem startup_equal : StartupExpected := startup_verified.equal

end Quic.Winsock.ARM64
