import Proofs.QuicShellFcntlX86Native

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

def entryState (s : Cpu) : Cpu :=
  op7 (op6 (op5 (op4 (op3 (op2 (op1 (op0 s)))))))


theorem reach (e : Loaded l p s) :
    Segment (engine p) p s (leadPlan p .x86) (entryState s) ∧
    (entryState s).rip = p.api ∧ Native p (entryState s) ∧
    args (entryState s) = requestAt p s ∧ Frame p s.mem (entryState s).mem := by
  let f := p.frame .x86
  have g := e.geometry
  obtain ⟨r0,r8,r16⟩ := inputRooms g
  let t1 := op0 s
  let t2 := op1 t1
  let t3 := op2 t2
  let t4 := op3 t3
  let t5 := op4 t4
  let t6 := op5 t5
  let t7 := op6 t6
  let t8 := op7 t7
  have dest : plus p.entry 21 + 5 + 42588 = p.stub := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.stub]
    change (0x100014410#64+l.slide)+21 + 5 + 42588 = 0x10001ea86#64+l.slide
    bv_omega
  have slot : p.stub + 6 + 30236 = p.slot := by
    rw [e.linked.stub,e.linked.slot]
    change 0x10001ea86#64+l.slide+6+30236 = 0x1000260a8#64+l.slide
    bv_omega
  have frameSp1 : t1.regs.rsp = f := by
    change s.regs.rsp-8 = _
    rw [e.sp];rfl
  have callSp : t6.regs.rsp = f := frameSp1
  have room : inside (p.stack .x86) f 8 := by
    simpa [plus] using g.room 0 8 (by decide) (by decide)
  have fm2 : Before p s.mem t2.mem := by
    change Before p s.mem (s.mem.writeSize .q t1.regs.rsp s.regs.rsi)
    rw [frameSp1]
    exact MemoryFrame.word _ _ _ fun _ h => offset_in g.stackValid room h
  have fm : Before p s.mem t8.mem := by
    change Before p s.mem (t2.mem.writeSize .q (t6.regs.rsp-8) (t6.rip+5))
    rw [callSp]
    exact fm2.trans (MemoryFrame.word _ _ _ fun _ h => offset_in g.stackValid g.callSlot h)
  have input2 : t2.regs.rdi = p.input := e.inputs.1
  have input3 : t3.regs.rdi = p.input := input2
  have input4 : t4.regs.rdi = p.input := input2
  have actual : args t8 = requestAt p s := by
    change Request.mk (t2.mem.readSize .q t2.regs.rdi) (t2.mem.readSize .q (t2.regs.rdi+8))
      (t2.mem.readSize .q (t2.regs.rdi+16)) = _
    rw [input2,readInput (t := t2) e (loosen fm2) _ r0,readInput (t := t2) e (loosen fm2) _ r8,
      readInput (t := t2) e (loosen fm2) _ r16];rfl
  have pc0 : s.rip = plus p.entry 0 := by
    simpa [plus] using e.pc
  have ev0 : observe s ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩ = ⟨plus p.entry 0,4,[]⟩ := by
    simp only [observe,pc0]
  have pc1 : t1.rip = plus p.entry 4 := by
    change s.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .q (.mem {base := some .rsp}) (.reg .rsi), 4⟩ = ⟨plus p.entry 4,4,[(.write,f,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,pc1,frameSp1]
  have pc2 : t2.rip = plus p.entry 8 := by
    change t1.rip+4 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := 16}), 4⟩ = ⟨plus p.entry 8,4,[(.read,p.input+16,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,pc2,input2]
  have pc3 : t3.rip = plus p.entry 12 := by
    change t2.rip+4 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.mov .q (.reg .rsi) (.mem {base := some .rdi, disp := 8}), 4⟩ = ⟨plus p.entry 12,4,[(.read,p.input+8,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,pc3,input3]
  have pc4 : t4.rip = plus p.entry 16 := by
    change t3.rip+4 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.mov .q (.reg .rdi) (.mem {base := some .rdi}), 3⟩ = ⟨plus p.entry 16,3,[(.read,p.input,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,pc4,input4]
  have pc5 : t5.rip = plus p.entry 19 := by
    change t4.rip+3 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ = ⟨plus p.entry 19,2,[]⟩ := by
    simp only [observe,pc5]
  have pc6 : t6.rip = plus p.entry 21 := by
    change t5.rip+2 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  have valid : canonical (t6.rip + 5 + 42588) = true := by
    rw [pc6,dest];exact canonicalStub e
  have native : Native p t8 := by
    refine ⟨e.live,e.df,congrArg (· - 8) callSp,alignedFrame g,?_,rfl⟩
    change (t2.mem.writeSize .q (t6.regs.rsp-8) (t6.rip+5)).readSize .q (f-8) = p.entry+26
    rw [callSp,Quic.DerIntGet.X86_64.readWordWrite,pc6];simp [plus,BitVec.add_assoc]
  have ev6 : observe t6 ⟨.call (.rel 42588), 5⟩ = ⟨plus p.entry 21,5,[(.write,f-8,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,pc6,callSp]
  have pc7 : t7.rip = p.stub := by
    change t6.rip + 5 + 42588 = _
    rw [pc6];exact dest
  have ev7 : observe t7 ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30236})), 6⟩ = ⟨plus p.stub 0,6,[(.read,p.slot,8)]⟩ := by
    change (⟨t7.rip,6,[(.read,t7.rip+6+30236,8)]⟩ : Event) = _
    rw [pc7,slot];simp [plus]
  have api : t8.rip = p.api := by
    change t7.mem.readSize .q (t7.rip+6+30236) = _
    rw [pc7,slot];exact e.slotValue (t := t7) fm
  have gate : canonical (t7.mem.readSize .q (t7.rip+6+30236)) = true := by
    change canonical t8.rip = true
    rw [api];exact e.canonicalApi
  refine ⟨?_,api,native,actual,loosen fm⟩
  simp only [leadPlan]
  refine congrStep (bodyStep (t := s) e (MemoryFrame.refl _ _) 0 4 (by decide) (by decide) (by decide)
    ⟨.bin .sub .q (.reg .rsp) (.imm 8), 4⟩ (by rfl) pc0 e.live ?_) ev0
  rw [op0_eq s e.live]
  refine congrStep (bodyStep (t := t1) e (MemoryFrame.refl _ _) 4 4 (by decide) (by decide) (by decide)
    ⟨.mov .q (.mem {base := some .rsp}) (.reg .rsi), 4⟩ (by rfl) pc1 e.live ?_) ev1
  rw [op1_eq t1 e.live]
  refine congrStep (bodyStep (t := t2) e (loosen fm2) 8 4 (by decide) (by decide) (by decide)
    ⟨.mov .q (.reg .rdx) (.mem {base := some .rdi, disp := 16}), 4⟩ (by rfl) pc2 e.live ?_) ev2
  rw [op2_eq t2 e.live]
  refine congrStep (bodyStep (t := t3) e (loosen fm2) 12 4 (by decide) (by decide) (by decide)
    ⟨.mov .q (.reg .rsi) (.mem {base := some .rdi, disp := 8}), 4⟩ (by rfl) pc3 e.live ?_) ev3
  rw [op3_eq t3 e.live]
  refine congrStep (bodyStep (t := t4) e (loosen fm2) 16 3 (by decide) (by decide) (by decide)
    ⟨.mov .q (.reg .rdi) (.mem {base := some .rdi}), 3⟩ (by rfl) pc4 e.live ?_) ev4
  rw [op4_eq t4 e.live]
  refine congrStep (bodyStep (t := t5) e (loosen fm2) 19 2 (by decide) (by decide) (by decide)
    ⟨.bin .xor .d (.reg .rax) (.reg .rax), 2⟩ (by rfl) pc5 e.live ?_) ev5
  rw [op5_eq t5 e.live]
  refine congrStep (bodyStep (t := t6) e (loosen fm2) 21 5 (by decide) (by decide) (by decide)
    ⟨.call (.rel 42588), 5⟩ (by rfl) pc6 e.live ?_) ev6
  rw [op6_eq t6 e.live valid]
  refine congrStep (bridgeStep (t := t7) e (loosen fm)
    ⟨.jmp (.indirect (.mem {ripRel := true, disp := 30236})), 6⟩ (by rfl) pc7 e.live ?_) ev7
  rw [op7_eq t7 e.live gate]
  exact .stop _ (.inl api)

end Quic.ShellFcntl.X86_64
