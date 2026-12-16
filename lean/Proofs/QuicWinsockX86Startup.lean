import Proofs.QuicWinsockX86Restore

namespace Quic.Winsock.X86_64
open Quic.Baseline
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.Put24.Contract (Load)
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

variable {l : Load .windowsX86} {k : Service} {p : Key} {s t u : Cpu} {es : List Event}

theorem startupFinish (e : Loaded .startup l p s) {c : BitVec 32} {v : Cpu}
    (reply : Reply .startup p (startupEntry s) c v) :
    ∃ t, Segment (engine .startup p) p v (tailPlan p .x86 .startup) t ∧
      (model .startup).Post p s c t := by
  let f := p.frame .x86 .startup
  have ready := startupReady e
  have fm := MemoryFrame.trans (startupMemory e) (replyFrame reply)
  let t1 := startup5 v
  let t2 := startup6 t1
  let t3 := startup7 t2

  have start : v.rip = plus p.entry 22 := by
    rw [reply.pc,ready.2.2.1];exact ready.2.2.2.2.1
  have restoreSp : t2.regs.rsp = p.sp := by
    change v.regs.rsp+456 = p.sp
    rw [reply.sp,ready.2.2.1];change p.sp-456-8+8+456 = p.sp;bv_omega
  have ret : t2.mem.readSize .q t2.regs.rsp = p.ret := by
    rw [restoreSp];exact savedReturn (t := t2) e fm
  have canon : canonical (t2.mem.readSize .q t2.regs.rsp) = true := by
    rw [ret];exact e.canonicalReturn
  have donePC : t3.rip = p.ret := ret
  refine ⟨t3,?path,donePC,⟨reply.live,?_,?_,reply.keep⟩,?_,rfl,fm⟩
  rotate_left
  · rw [e.sp,e.ret];exact donePC
  · change t2.regs.rsp+8 = s.regs.rsp+8
    rw [restoreSp,e.sp]
  · change Value.trunc .d v.regs.rax = c.zeroExtend 64
    rw [lowResult,reply.result]
  have pc0 : v.rip = plus p.entry 22 := by
    exact start
  have ev0 : observe v ⟨.mov .d (.reg .rax) (.reg .rax), 2⟩ = ⟨plus p.entry 22,2,[]⟩ := by
    simp only [observe,pc0]
  have pc1 : t1.rip = plus p.entry 24 := by
    change v.rip+2 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.bin .add .q (.reg .rsp) (.imm 456), 7⟩ = ⟨plus p.entry 24,7,[]⟩ := by
    simp only [observe,pc1]
  have pc2 : t2.rip = plus p.entry 31 := by
    change t1.rip+7 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.ret, 1⟩ = ⟨plus p.entry 31,1,[(.read,p.sp,8)]⟩ := by
    simp [observe,pc2,restoreSp]
  simp only [tailPlan]
  refine congrStep (bodyStep (t := v) e fm 22 2 (by decide) (by decide) (by decide)
    ⟨.mov .d (.reg .rax) (.reg .rax), 2⟩ (by rfl) pc0 reply.live ?_) ev0
  rw [startup5_eq v reply.live]
  refine congrStep (bodyStep (t := t1) e fm 24 7 (by decide) (by decide) (by decide)
    ⟨.bin .add .q (.reg .rsp) (.imm 456), 7⟩ (by rfl) pc1 reply.live ?_) ev1
  rw [startup6_eq t1 reply.live]
  refine congrStep (bodyStep (t := t2) e fm 31 1 (by decide) (by decide) (by decide)
    ⟨.ret, 1⟩ (by rfl) pc2 reply.live ?_) ev2
  rw [startup7_eq t2 reply.live canon]
  exact .stop _ (.inr donePC)

theorem startup_verified : (model .startup).Verified := by
  intro l p s load
  have e : Loaded .startup l p s := load
  obtain ⟨head,api⟩ := startupHead e
  refine ⟨⟨e.geometry,e.geometry.safe,plan_length p .x86 .startup⟩,startupEntry s,
    head,api,startupReady e,rfl,fun code _ => possible _ code,?_⟩
  intro code _ v reply
  exact startupFinish e reply

theorem startup_equal : StartupExpected := startup_verified.equal

end Quic.Winsock.X86_64
