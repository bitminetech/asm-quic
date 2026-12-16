import Proofs.QuicWinsockX86Ioctl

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

set_option linter.unusedSimpArgs false in
theorem resetFinish (e : Loaded .reset l p s) {c : BitVec 32} {v : Cpu}
    (reply : Reply .reset p (resetEntry s) c v) :
    ∃ t, Segment (engine .reset p) p v (tailPlan p .x86 .reset) t ∧
      (model .reset).Post p s c t := by
  let f := p.frame .x86 .reset
  have ready := resetReady e
  have fm := MemoryFrame.trans (resetMemory e) (replyFrame reply)
  let t1 := reset14 v
  let t2 := reset15 t1
  let t3 := reset16 t2
  let t4 := reset17 t3
  let t5 := reset18 t4

  have start : v.rip = plus p.entry 82 := by
    rw [reply.pc,ready.2.2.1];exact ready.2.2.2.2.1
  have outPtr : t1.regs.rsi = p.output := reply.rsi.trans (e.inputs rfl).2
  have store : t2.mem = v.mem.writeSize .q p.output (c.zeroExtend 64) := by
    change v.mem.writeSize .q t1.regs.rsi (Value.trunc .d v.regs.rax) = _
    rw [outPtr,lowResult,reply.result]
  have after : Frame .reset p s.mem t2.mem := by
    rw [store]
    exact fm.trans (MemoryFrame.word _ _ _ fun _ h => .inr ⟨rfl,offset_in
      (e.geometry.arguments rfl).2.1 (show inside p.outSlot p.output 8 from
        ⟨Nat.le_refl _,Nat.le_refl _⟩) h⟩)
  have restoreSp : t4.regs.rsp = p.sp := by
    change v.regs.rsp+88 = p.sp
    rw [reply.sp,ready.2.2.1];change p.sp-88-8+8+88 = p.sp;bv_omega
  have ret : t4.mem.readSize .q t4.regs.rsp = p.ret := by
    rw [restoreSp];exact savedReturn (t := t4) e after
  have canon : canonical (t4.mem.readSize .q t4.regs.rsp) = true := by
    rw [ret];exact e.canonicalReturn
  have donePC : t5.rip = p.ret := ret
  refine ⟨t5,?_,donePC,⟨reply.live,?_,?_,reply.keep⟩,rfl,?_,after⟩
  rotate_left
  · rw [e.sp,e.ret];exact donePC
  · change t4.regs.rsp+8 = s.regs.rsp+8
    rw [restoreSp,e.sp]
  · change some (t2.mem.readSize .q p.output) = some (c.zeroExtend 64)
    rw [store,Quic.DerIntGet.X86_64.readWordWrite]
  have pc0 : v.rip = plus p.entry 82 := by
    exact start
  have ev0 : observe v ⟨.mov .d (.reg .rax) (.reg .rax), 2⟩ = ⟨plus p.entry 82,2,[]⟩ := by
    simp only [observe,pc0]
  have pc1 : t1.rip = plus p.entry 84 := by
    change v.rip+2 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩ = ⟨plus p.entry 84,3,[(.write,p.output,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,pc1,outPtr]
  have pc2 : t2.rip = plus p.entry 87 := by
    change t1.rip+3 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ = ⟨plus p.entry 87,2,[]⟩ := by
    simp only [observe,pc2]
  have pc3 : t3.rip = plus p.entry 89 := by
    change t2.rip+2 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.bin .add .q (.reg .rsp) (.imm 88), 4⟩ = ⟨plus p.entry 89,4,[]⟩ := by
    simp only [observe,pc3]
  have pc4 : t4.rip = plus p.entry 93 := by
    change t3.rip+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.ret, 1⟩ = ⟨plus p.entry 93,1,[(.read,p.sp,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,pc4,restoreSp]
  simp only [tailPlan]
  refine congrStep (bodyStep (t := v) e fm 82 2 (by decide) (by decide) (by decide)
    ⟨.mov .d (.reg .rax) (.reg .rax), 2⟩ (by rfl) pc0 reply.live ?_) ev0
  rw [reset14_eq v reply.live]
  refine congrStep (bodyStep (t := t1) e fm 84 3 (by decide) (by decide) (by decide)
    ⟨.mov .q (.mem {base := some .rsi}) (.reg .rax), 3⟩ (by rfl) pc1 reply.live ?_) ev1
  rw [reset15_eq t1 reply.live]
  refine congrStep (bodyStep (t := t2) e after 87 2 (by decide) (by decide) (by decide)
    ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (by rfl) pc2 reply.live ?_) ev2
  rw [reset16_eq t2 reply.live]
  refine congrStep (bodyStep (t := t3) e after 89 4 (by decide) (by decide) (by decide)
    ⟨.bin .add .q (.reg .rsp) (.imm 88), 4⟩ (by rfl) pc3 reply.live ?_) ev3
  rw [reset17_eq t3 reply.live]
  refine congrStep (bodyStep (t := t4) e after 93 1 (by decide) (by decide) (by decide)
    ⟨.ret, 1⟩ (by rfl) pc4 reply.live ?_) ev4
  rw [reset18_eq t4 reply.live canon]
  exact .stop _ (.inr donePC)

theorem reset_verified : (model .reset).Verified := by
  intro l p s load
  have e : Loaded .reset l p s := load
  obtain ⟨head,api⟩ := resetHead e
  refine ⟨⟨e.geometry,e.geometry.safe,plan_length p .x86 .reset⟩,resetEntry s,
    head,api,resetReady e,(resetArgs e),fun code _ => possible _ code,?_⟩
  intro code _ v reply
  exact resetFinish e reply

theorem reset_equal : ResetExpected := reset_verified.equal

end Quic.Winsock.X86_64
