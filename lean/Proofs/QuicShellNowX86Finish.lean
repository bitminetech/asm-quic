import Proofs.QuicShellNowX86Value

namespace Quic.ShellNow.X86_64
open Quic.Baseline
open Quic.Winsock (plus reads)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.Put24.Contract (Load)
open Quic.Winsock.X86_64 (CoreKeep ABI)
open X86

set_option maxRecDepth 32000
set_option maxHeartbeats 4500000

variable {l : Load .windowsX86} {p : Key} {s t u : Cpu} {es : List Event}


theorem coreTrans {x y z : Cpu} (a : CoreKeep x y) (b : CoreKeep y z) : CoreKeep x z := by
  obtain ⟨a1,a2,a3,a4,a5,a6,_,a8,a9,a10⟩ := a
  obtain ⟨b1,b2,b3,b4,b5,b6,b7,b8,b9,b10⟩ := b
  exact ⟨b1.trans a1,b2.trans a2,b3.trans a3,b4.trans a4,b5.trans a5,b6.trans a6,
    b7,b8.trans a8,b9.trans a9,b10.trans a10⟩

theorem finish (e : Loaded l p s) {r : Reading} (ok : Valid r) {x v : Cpu}
    (first : Reply .counter p (counterEntry s) r.ticks x)
    (ready₁ : Native .counter p (counterEntry s))
    (reply : Reply .frequency p (frequencyEntry x) r.frequency v)
    (ready : Native .frequency p (frequencyEntry x)) (fm : Frame p s.mem v.mem) :
    ∃ t, Segment (engine p) p v (tailPlan p .x86) t ∧ model.Post p s r t := by
  let f := p.frame .x86
  obtain ⟨ticks,freq⟩ := values e first ready₁ reply ready
  let t1 := op7 v
  let t2 := op8 t1
  let t3 := op9 t2
  let t4 := op10 t3
  let t5 := op11 t4
  let t6 := op12 t5
  let t7 := op13 t6
  let t8 := op14 t7
  have start : v.rip = plus p.entry 24 := by
    rw [reply.pc,ready.2.2.1];exact ready.2.2.2.2.1
  have frameSp0 : v.regs.rsp = f := by
    rw [reply.sp,ready.2.2.1];exact BitVec.sub_add_cancel _ _
  have frameSp3 : t3.regs.rsp = f := frameSp0
  obtain ⟨valid,data⟩ := compute v ok ticks freq
  have outPtr : t4.regs.rdi = p.output := reply.rdi.trans (first.rdi.trans e.output)
  have store : t5.mem = v.mem.writeSize .q p.output (result r) := by
    change v.mem.writeSize .q t4.regs.rdi t4.regs.rax = _
    have out : t4.regs.rax = result r := data
    rw [outPtr,out]
  have after : Frame p s.mem t5.mem := by
    rw [store]
    exact fm.trans (MemoryFrame.word _ _ _ fun _ h => .inr (offset_in
      e.geometry.outValid (show inside p.outSlot p.output 8 from
        ⟨Nat.le_refl _,Nat.le_refl _⟩) h))
  have restoreSp : t7.regs.rsp = p.sp := by
    change v.regs.rsp+56 = p.sp
    rw [frameSp0];change p.sp-56+56 = p.sp;bv_omega
  have ret : t7.mem.readSize .q t7.regs.rsp = p.ret := by
    rw [restoreSp];exact savedReturn (t := t7) e after
  have canon : canonical (t7.mem.readSize .q t7.regs.rsp) = true := by
    rw [ret];exact e.canonicalReturn
  have donePC : t8.rip = p.ret := ret
  have kept : CoreKeep s v := coreTrans (y := x) first.keep reply.keep
  refine ⟨t8,?_,donePC,⟨reply.live,?_,?_,kept⟩,rfl,?_,after⟩
  rotate_left
  · rw [e.sp,e.ret];exact donePC
  · change t7.regs.rsp+8 = s.regs.rsp+8
    rw [restoreSp,e.sp]
  · change t5.mem.readSize .q p.output = result r
    rw [store,Quic.DerIntGet.X86_64.readWordWrite]
  have pc0 : v.rip = plus p.entry 24 := by
    exact start
  have ev0 : observe v ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩ = ⟨plus p.entry 24,5,[(.read,f+32,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,pc0,frameSp0]
  have pc1 : t1.rip = plus p.entry 29 := by
    change v.rip+5 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .d (.reg .rcx) (.imm 1000000), 5⟩ = ⟨plus p.entry 29,5,[]⟩ := by
    simp only [observe,pc1]
  have pc2 : t2.rip = plus p.entry 34 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.muldiv .mul .q (.reg .rcx), 3⟩ = ⟨plus p.entry 34,3,[]⟩ := by
    simp only [observe,pc2]
  have pc3 : t3.rip = plus p.entry 37 := by
    change t2.rip+3 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.muldiv .div .q (.mem {base := some .rsp, disp := 40}), 5⟩ = ⟨plus p.entry 37,5,[(.read,f+40,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,pc3,frameSp3]
  have pc4 : t4.rip = plus p.entry 42 := by
    change t3.rip+5 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.mov .q (.mem {base := some .rdi}) (.reg .rax), 3⟩ = ⟨plus p.entry 42,3,[(.write,p.output,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,pc4,outPtr]
  have pc5 : t5.rip = plus p.entry 45 := by
    change t4.rip+3 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ = ⟨plus p.entry 45,2,[]⟩ := by
    simp only [observe,pc5]
  have pc6 : t6.rip = plus p.entry 47 := by
    change t5.rip+2 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  have ev6 : observe t6 ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩ = ⟨plus p.entry 47,4,[]⟩ := by
    simp only [observe,pc6]
  have pc7 : t7.rip = plus p.entry 51 := by
    change t6.rip+4 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  have ev7 : observe t7 ⟨.ret, 1⟩ = ⟨plus p.entry 51,1,[(.read,p.sp,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,pc7,restoreSp]
  simp only [tailPlan]
  refine congrStep (bodyStep (t := v) e fm 24 5 (by decide) (by decide) (by decide)
    ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 32}), 5⟩ (by rfl) pc0 reply.live ?_) ev0
  rw [op7_eq v reply.live]
  refine congrStep (bodyStep (t := t1) e fm 29 5 (by decide) (by decide) (by decide)
    ⟨.mov .d (.reg .rcx) (.imm 1000000), 5⟩ (by rfl) pc1 reply.live ?_) ev1
  rw [op8_eq t1 reply.live]
  refine congrStep (bodyStep (t := t2) e fm 34 3 (by decide) (by decide) (by decide)
    ⟨.muldiv .mul .q (.reg .rcx), 3⟩ (by rfl) pc2 reply.live ?_) ev2
  rw [op9_eq t2 reply.live]
  refine congrStep (bodyStep (t := t3) e fm 37 5 (by decide) (by decide) (by decide)
    ⟨.muldiv .div .q (.mem {base := some .rsp, disp := 40}), 5⟩ (by rfl) pc3 reply.live ?_) ev3
  rw [op10_eq t3 reply.live valid]
  refine congrStep (bodyStep (t := t4) e fm 42 3 (by decide) (by decide) (by decide)
    ⟨.mov .q (.mem {base := some .rdi}) (.reg .rax), 3⟩ (by rfl) pc4 reply.live ?_) ev4
  rw [op11_eq t4 reply.live]
  refine congrStep (bodyStep (t := t5) e after 45 2 (by decide) (by decide) (by decide)
    ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (by rfl) pc5 reply.live ?_) ev5
  rw [op12_eq t5 reply.live]
  refine congrStep (bodyStep (t := t6) e after 47 4 (by decide) (by decide) (by decide)
    ⟨.bin .add .q (.reg .rsp) (.imm 56), 4⟩ (by rfl) pc6 reply.live ?_) ev6
  rw [op13_eq t6 reply.live]
  refine congrStep (bodyStep (t := t7) e after 51 1 (by decide) (by decide) (by decide)
    ⟨.ret, 1⟩ (by rfl) pc7 reply.live ?_) ev7
  rw [op14_eq t7 reply.live canon]
  exact .stop _ (.inl donePC)

end Quic.ShellNow.X86_64
