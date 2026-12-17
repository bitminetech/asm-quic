import Proofs.QuicShellFcntlX86Head

namespace Quic.ShellFcntl.X86_64
open Quic.Baseline
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.Put24.Contract (Load)
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

variable {l : Load .macosX86} {p : Key} {s t u : Cpu} {es : List Event}

theorem finishFullFrame (e : Loaded l p s) {v : Cpu} {c : BitVec 32}
    (reply : Reply p (entryState s) c v) :
    ∃ t, Segment (engine p) p v (tailPlan p .x86) t ∧ model.Post p s c t ∧
      (∀ x, p.slotRegion.Contains x → t.mem.read x = v.mem.read x) := by
  let f := p.frame .x86
  obtain ⟨_,_,ready,_,before⟩ := reach e
  have fm := MemoryFrame.trans (loosen before) (replyFrame reply)
  let t1 := op8 v
  let t2 := op9 t1
  let t3 := op10 t2
  let t4 := op11 t3
  let t5 := op12 t4
  let t6 := op13 t5
  have start : v.rip = plus p.entry 26 := by
    rw [reply.pc,ready.2.2.1];exact ready.2.2.2.2.1
  have frameSp0 : v.regs.rsp = f := by
    rw [reply.sp,ready.2.2.1];exact BitVec.sub_add_cancel _ _
  have room : inside (p.stack .x86) f 8 := by
    simpa [plus] using e.geometry.room 0 8 (by decide) (by decide)
  have outPtr : t2.regs.rcx = p.output := by
    change v.mem.readSize .q v.regs.rsp = _
    rw [frameSp0,hold e.geometry reply f room (Nat.le_refl _)]
    change ((s.mem.writeSize .q (s.regs.rsp-8) s.regs.rsi).writeSize .q
      (s.regs.rsp-8-8) (s.rip+4+4+4+4+3+2+5)).readSize .q f = _
    have loc : s.regs.rsp-8 = f := by rw [e.sp];rfl
    rw [loc,e.inputs.2]
    have fm₀ : MemoryFrame (fun a => ∃ i : Nat, i < 8 ∧ a = f-8 + BitVec.ofNat 64 i)
        (s.mem.writeSize .q f p.output)
        ((s.mem.writeSize .q f p.output).writeSize .q (f-8) (s.rip+4+4+4+4+3+2+5)) :=
      MemoryFrame.word _ _ _ fun i h => ⟨i,h,rfl⟩
    rw [MemoryFrame.read64 fm₀ f,Quic.DerIntGet.X86_64.readWordWrite]
    rintro i hi ⟨j,hj,eq⟩
    bv_omega
  have store : t3.mem = v.mem.writeSize .q p.output (c.zeroExtend 64) := by
    change v.mem.writeSize .q t2.regs.rcx (Value.trunc .d v.regs.rax) = _
    rw [outPtr,lowResult,reply.result]
  have after : Frame p s.mem t3.mem := by
    rw [store]
    exact fm.trans (MemoryFrame.word _ _ _ fun _ h => .inr (.inl (offset_in
      e.geometry.arguments.2.1 (show inside p.outSlot p.output 8 from
        ⟨Nat.le_refl _,Nat.le_refl _⟩) h)))
  have restoreSp : t5.regs.rsp = p.sp := by
    change v.regs.rsp+8 = p.sp
    rw [frameSp0];exact BitVec.sub_add_cancel _ _
  have ret : t5.mem.readSize .q t5.regs.rsp = p.ret := by
    rw [restoreSp];exact savedReturn (t := t5) e after
  have canon : canonical (t5.mem.readSize .q t5.regs.rsp) = true := by
    rw [ret];exact e.canonicalReturn
  have slotFixed (x) (hit : p.slotRegion.Contains x) : t6.mem.read x = v.mem.read x := by
    change t3.mem.read x = v.mem.read x
    rw [store]
    have fr : MemoryFrame p.outSlot.Contains v.mem (v.mem.writeSize .q p.output (c.zeroExtend 64)) :=
      MemoryFrame.word _ _ _ fun _ h => offset_in e.geometry.arguments.2.1
        (show inside p.outSlot p.output 8 from ⟨Nat.le_refl _,Nat.le_refl _⟩) h
    exact fr x (e.geometry.protectedSlot x hit).2
  have donePC : t6.rip = p.ret := ret
  refine ⟨t6,?_,⟨donePC,⟨reply.live,?_,?_,reply.keep⟩,rfl,?_,after⟩,slotFixed⟩
  rotate_left
  · rw [e.sp,e.ret];exact donePC
  · change t5.regs.rsp+8 = s.regs.rsp+8
    rw [restoreSp,e.sp]
  · change t3.mem.readSize .q p.output = c.zeroExtend 64
    rw [store,Quic.DerIntGet.X86_64.readWordWrite]
  have pc0 : v.rip = plus p.entry 26 := by
    exact start
  have ev0 : observe v ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩ = ⟨plus p.entry 26,4,[(.read,f,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,pc0,frameSp0]
  have pc1 : t1.rip = plus p.entry 30 := by
    change v.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .d (.reg .rax) (.reg .rax), 2⟩ = ⟨plus p.entry 30,2,[]⟩ := by
    simp only [observe,pc1]
  have pc2 : t2.rip = plus p.entry 32 := by
    change t1.rip+2 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax), 3⟩ = ⟨plus p.entry 32,3,[(.write,p.output,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,pc2,outPtr]
  have pc3 : t3.rip = plus p.entry 35 := by
    change t2.rip+3 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ = ⟨plus p.entry 35,2,[]⟩ := by
    simp only [observe,pc3]
  have pc4 : t4.rip = plus p.entry 37 := by
    change t3.rip+2 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩ = ⟨plus p.entry 37,4,[]⟩ := by
    simp only [observe,pc4]
  have pc5 : t5.rip = plus p.entry 41 := by
    change t4.rip+4 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 ⟨.ret, 1⟩ = ⟨plus p.entry 41,1,[(.read,p.sp,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,pc5,restoreSp]
  simp only [tailPlan]
  refine congrStep (bodyStep (t := v) e fm 26 4 (by decide) (by decide) (by decide)
    ⟨.mov .q (.reg .rcx) (.mem {base := some .rsp}), 4⟩ (by rfl) pc0 reply.live ?_) ev0
  rw [op8_eq v reply.live]
  refine congrStep (bodyStep (t := t1) e fm 30 2 (by decide) (by decide) (by decide)
    ⟨.mov .d (.reg .rax) (.reg .rax), 2⟩ (by rfl) pc1 reply.live ?_) ev1
  rw [op9_eq t1 reply.live]
  refine congrStep (bodyStep (t := t2) e fm 32 3 (by decide) (by decide) (by decide)
    ⟨.mov .q (.mem {base := some .rcx}) (.reg .rax), 3⟩ (by rfl) pc2 reply.live ?_) ev2
  rw [op10_eq t2 reply.live]
  refine congrStep (bodyStep (t := t3) e after 35 2 (by decide) (by decide) (by decide)
    ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (by rfl) pc3 reply.live ?_) ev3
  rw [op11_eq t3 reply.live]
  refine congrStep (bodyStep (t := t4) e after 37 4 (by decide) (by decide) (by decide)
    ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩ (by rfl) pc4 reply.live ?_) ev4
  rw [op12_eq t4 reply.live]
  refine congrStep (bodyStep (t := t5) e after 41 1 (by decide) (by decide) (by decide)
    ⟨.ret, 1⟩ (by rfl) pc5 reply.live ?_) ev5
  rw [op13_eq t5 reply.live canon]
  exact .stop _ (.inr donePC)

theorem finish (e : Loaded l p s) {v : Cpu} {c : BitVec 32}
    (reply : Reply p (entryState s) c v) :
    ∃ t, Segment (engine p) p v (tailPlan p .x86) t ∧ model.Post p s c t := by
  obtain ⟨t,path,out,_⟩ := finishFullFrame e reply
  exact ⟨t,path,out⟩

theorem verified : model.Verified := by
  intro l p s load
  have e : Loaded l p s := load
  obtain ⟨head,api,native,actual,_⟩ := reach e
  refine ⟨⟨e.geometry,e.geometry.safe,?_⟩,entryState s,head,api,native,actual,
    fun c _ => possible _ c,fun _ _ _ reply => finish e reply⟩
  change 8+1+6 ≤ 27
  decide

theorem macos_equal : Expected := verified.equal

end Quic.ShellFcntl.X86_64
