import Proofs.QuicWinsockX86Request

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
theorem resetHead (e : Loaded .reset l p s) :
    Segment (engine .reset p) p s (leadPlan p .x86 .reset) (resetEntry s) ∧
      (resetEntry s).rip = p.api := by
  let f := p.frame .x86 .reset
  have g := e.geometry
  let t1 := reset0 s
  let t2 := reset1 t1
  let t3 := reset2 t2
  let t4 := reset3 t3
  let t5 := reset4 t4
  let t6 := reset5 t5
  let t7 := reset6 t6
  let t8 := reset7 t7
  let t9 := reset8 t8
  let t10 := reset9 t9
  let t11 := reset10 t10
  let t12 := reset11 t11
  let t13 := reset12 t12
  let t14 := reset13 t13
  have dest : plus p.entry 77 + 5 + 4206 = p.stub := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.stub]
    change (0x14001f540#64+l.slide)+77 + 5 + 4206 = 0x140020600#64+l.slide
    bv_omega
  have slot : p.stub + 6 + 5514 = p.slot := by
    rw [e.linked.stub,e.linked.slot]
    change 0x140020600#64+l.slide+6+5514 = 0x140021b90#64+l.slide
    bv_omega
  have fm := resetMemory e
  have fd : t2.regs.rdi = p.input := (e.inputs rfl).1
  have sp : s.regs.rsp-88 = f := by rw [e.sp];rfl
  have frameSp1 : t1.regs.rsp = f := sp
  have fm2 : Frame .reset p s.mem t2.mem := by
    change Frame .reset p s.mem (t1.mem.writeSize .d (t1.regs.rsp+72) 0)
    rw [frameSp1]
    exact clearFrame _ _ (fun _ h =>
      .inl (offset_in g.stackValid (g.room 72 4 (by decide) (by decide)) h))
  have frameSp6 : t6.regs.rsp = f := sp
  have fm7 : Frame .reset p s.mem t7.mem := by
    change Frame .reset p s.mem (t6.mem.writeSize .q (t6.regs.rsp+32) 0)
    rw [frameSp6]
    exact fm2.trans (MemoryFrame.word _ _ _ fun _ h =>
      .inl (offset_in g.stackValid (g.room 32 8 (by decide) (by decide)) h))
  have frameSp7 : t7.regs.rsp = f := sp
  have fm8 : Frame .reset p s.mem t8.mem := by
    change Frame .reset p s.mem (t7.mem.writeSize .q (t7.regs.rsp+40) 0)
    rw [frameSp7]
    exact fm7.trans (MemoryFrame.word _ _ _ fun _ h =>
      .inl (offset_in g.stackValid (g.room 40 8 (by decide) (by decide)) h))
  have frameSp9 : t9.regs.rsp = f := sp
  have fm10 : Frame .reset p s.mem t10.mem := by
    change Frame .reset p s.mem (t9.mem.writeSize .q (t9.regs.rsp+48) t9.regs.rax)
    rw [frameSp9]
    exact fm8.trans (MemoryFrame.word _ _ _ fun _ h =>
      .inl (offset_in g.stackValid (g.room 48 8 (by decide) (by decide)) h))
  have frameSp10 : t10.regs.rsp = f := sp
  have fm11 : Frame .reset p s.mem t11.mem := by
    change Frame .reset p s.mem (t10.mem.writeSize .q (t10.regs.rsp+56) 0)
    rw [frameSp10]
    exact fm10.trans (MemoryFrame.word _ _ _ fun _ h =>
      .inl (offset_in g.stackValid (g.room 56 8 (by decide) (by decide)) h))
  have frameSp11 : t11.regs.rsp = f := sp
  have fm12 : Frame .reset p s.mem t12.mem := by
    change Frame .reset p s.mem (t11.mem.writeSize .q (t11.regs.rsp+64) 0)
    rw [frameSp11]
    exact fm11.trans (MemoryFrame.word _ _ _ fun _ h =>
      .inl (offset_in g.stackValid (g.room 64 8 (by decide) (by decide)) h))
  have pc0 : s.rip = plus p.entry 0 := by
    simpa [plus] using e.pc
  have ev0 : observe s ⟨.bin .sub .q (.reg .rsp) (.imm 88), 4⟩ = ⟨plus p.entry 0,4,[]⟩ := by
    simp only [observe,pc0]
  have pc1 : t1.rip = plus p.entry 4 := by
    change s.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.mov .d (.mem {base := some .rsp, disp := 72}) (.imm 0), 8⟩ = ⟨plus p.entry 4,8,[(.write,f+72,4)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,pc1,frameSp1]
  have pc2 : t2.rip = plus p.entry 12 := by
    change t1.rip+8 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi}), 3⟩ = ⟨plus p.entry 12,3,[(.read,p.input,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,pc2,fd]
  have pc3 : t3.rip = plus p.entry 15 := by
    change t2.rip+3 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have ev3 : observe t3 ⟨.mov .d (.reg .rdx) (.imm 0x9800000c), 5⟩ = ⟨plus p.entry 15,5,[]⟩ := by
    simp only [observe,pc3]
  have pc4 : t4.rip = plus p.entry 20 := by
    change t3.rip+5 = _
    rw [pc3];simp [plus, BitVec.add_assoc]
  have ev4 : observe t4 ⟨.lea .q .r8 {base := some .rsp, disp := 72}, 5⟩ = ⟨plus p.entry 20,5,[]⟩ := by
    simp only [observe,pc4]
  have pc5 : t5.rip = plus p.entry 25 := by
    change t4.rip+5 = _
    rw [pc4];simp [plus, BitVec.add_assoc]
  have ev5 : observe t5 ⟨.mov .d (.reg .r9) (.imm 4), 6⟩ = ⟨plus p.entry 25,6,[]⟩ := by
    simp only [observe,pc5]
  have pc6 : t6.rip = plus p.entry 31 := by
    change t5.rip+6 = _
    rw [pc5];simp [plus, BitVec.add_assoc]
  have ev6 : observe t6 ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 0), 9⟩ = ⟨plus p.entry 31,9,[(.write,f+32,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,pc6,frameSp6]
  have pc7 : t7.rip = plus p.entry 40 := by
    change t6.rip+9 = _
    rw [pc6];simp [plus, BitVec.add_assoc]
  have ev7 : observe t7 ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 0), 9⟩ = ⟨plus p.entry 40,9,[(.write,f+40,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,pc7,frameSp7]
  have pc8 : t8.rip = plus p.entry 49 := by
    change t7.rip+9 = _
    rw [pc7];simp [plus, BitVec.add_assoc]
  have ev8 : observe t8 ⟨.lea .q .rax {base := some .rsp, disp := 76}, 5⟩ = ⟨plus p.entry 49,5,[]⟩ := by
    simp only [observe,pc8]
  have pc9 : t9.rip = plus p.entry 54 := by
    change t8.rip+5 = _
    rw [pc8];simp [plus, BitVec.add_assoc]
  have ev9 : observe t9 ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rax), 5⟩ = ⟨plus p.entry 54,5,[(.write,f+48,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,pc9,frameSp9]
  have pc10 : t10.rip = plus p.entry 59 := by
    change t9.rip+5 = _
    rw [pc9];simp [plus, BitVec.add_assoc]
  have ev10 : observe t10 ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.imm 0), 9⟩ = ⟨plus p.entry 59,9,[(.write,f+56,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,pc10,frameSp10]
  have pc11 : t11.rip = plus p.entry 68 := by
    change t10.rip+9 = _
    rw [pc10];simp [plus, BitVec.add_assoc]
  have ev11 : observe t11 ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.imm 0), 9⟩ = ⟨plus p.entry 68,9,[(.write,f+64,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,pc11,frameSp11]
  have pc12 : t12.rip = plus p.entry 77 := by
    change t11.rip+9 = _
    rw [pc11];simp [plus, BitVec.add_assoc]
  have callSp : t12.regs.rsp = f := sp
  have valid : canonical (t12.rip + 5 + 4206) = true := by
    rw [pc12,dest];exact canonicalStub e
  have ev12 : observe t12 ⟨.call (.rel 4206), 5⟩ = ⟨plus p.entry 77,5,[(.write,f-8,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,pc12,callSp]
  have pc13 : t13.rip = p.stub := by
    change t12.rip + 5 + 4206 = _
    rw [pc12];exact dest
  have ev13 : observe t13 ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5514})), 6⟩ = ⟨plus p.stub 0,6,[(.read,p.slot,8)]⟩ := by
    change (⟨t13.rip,6,[(.read,t13.rip+6+5514,8)]⟩ : Event) = _
    rw [pc13,slot];simp [plus]
  have api : t14.rip = p.api := by
    change t13.mem.readSize .q (t13.rip+6+5514) = _
    rw [pc13,slot];exact e.slotValue (t := t13) fm
  have gate : canonical (t13.mem.readSize .q (t13.rip+6+5514)) = true := by
    change canonical t14.rip = true
    rw [api];exact e.canonicalApi
  refine ⟨?_,api⟩
  simp only [leadPlan]
  refine congrStep (bodyStep (t := s) e (MemoryFrame.refl _ _) 0 4 (by decide) (by decide) (by decide)
    ⟨.bin .sub .q (.reg .rsp) (.imm 88), 4⟩ (by rfl) pc0 e.live ?_) ev0
  rw [reset0_eq s e.live]
  refine congrStep (bodyStep (t := t1) e (MemoryFrame.refl _ _) 4 8 (by decide) (by decide) (by decide)
    ⟨.mov .d (.mem {base := some .rsp, disp := 72}) (.imm 0), 8⟩ (by rfl) pc1 e.live ?_) ev1
  rw [reset1_eq t1 e.live]
  refine congrStep (bodyStep (t := t2) e fm2 12 3 (by decide) (by decide) (by decide)
    ⟨.mov .q (.reg .rcx) (.mem {base := some .rdi}), 3⟩ (by rfl) pc2 e.live ?_) ev2
  rw [reset2_eq t2 e.live]
  refine congrStep (bodyStep (t := t3) e fm2 15 5 (by decide) (by decide) (by decide)
    ⟨.mov .d (.reg .rdx) (.imm 0x9800000c), 5⟩ (by rfl) pc3 e.live ?_) ev3
  rw [reset3_eq t3 e.live]
  refine congrStep (bodyStep (t := t4) e fm2 20 5 (by decide) (by decide) (by decide)
    ⟨.lea .q .r8 {base := some .rsp, disp := 72}, 5⟩ (by rfl) pc4 e.live ?_) ev4
  rw [reset4_eq t4 e.live]
  refine congrStep (bodyStep (t := t5) e fm2 25 6 (by decide) (by decide) (by decide)
    ⟨.mov .d (.reg .r9) (.imm 4), 6⟩ (by rfl) pc5 e.live ?_) ev5
  rw [reset5_eq t5 e.live]
  refine congrStep (bodyStep (t := t6) e fm2 31 9 (by decide) (by decide) (by decide)
    ⟨.mov .q (.mem {base := some .rsp, disp := 32}) (.imm 0), 9⟩ (by rfl) pc6 e.live ?_) ev6
  rw [reset6_eq t6 e.live]
  refine congrStep (bodyStep (t := t7) e fm7 40 9 (by decide) (by decide) (by decide)
    ⟨.mov .q (.mem {base := some .rsp, disp := 40}) (.imm 0), 9⟩ (by rfl) pc7 e.live ?_) ev7
  rw [reset7_eq t7 e.live]
  refine congrStep (bodyStep (t := t8) e fm8 49 5 (by decide) (by decide) (by decide)
    ⟨.lea .q .rax {base := some .rsp, disp := 76}, 5⟩ (by rfl) pc8 e.live ?_) ev8
  rw [reset8_eq t8 e.live]
  refine congrStep (bodyStep (t := t9) e fm8 54 5 (by decide) (by decide) (by decide)
    ⟨.mov .q (.mem {base := some .rsp, disp := 48}) (.reg .rax), 5⟩ (by rfl) pc9 e.live ?_) ev9
  rw [reset9_eq t9 e.live]
  refine congrStep (bodyStep (t := t10) e fm10 59 9 (by decide) (by decide) (by decide)
    ⟨.mov .q (.mem {base := some .rsp, disp := 56}) (.imm 0), 9⟩ (by rfl) pc10 e.live ?_) ev10
  rw [reset10_eq t10 e.live]
  refine congrStep (bodyStep (t := t11) e fm11 68 9 (by decide) (by decide) (by decide)
    ⟨.mov .q (.mem {base := some .rsp, disp := 64}) (.imm 0), 9⟩ (by rfl) pc11 e.live ?_) ev11
  rw [reset11_eq t11 e.live]
  refine congrStep (bodyStep (t := t12) e fm12 77 5 (by decide) (by decide) (by decide)
    ⟨.call (.rel 4206), 5⟩ (by rfl) pc12 e.live ?_) ev12
  rw [reset12_eq t12 e.live valid]
  refine congrStep (bridgeStep (t := t13) e fm
    ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5514})), 6⟩ (by rfl) pc13 e.live ?_) ev13
  rw [reset13_eq t13 e.live gate]
  exact .stop _ (.inl api)

end Quic.Winsock.X86_64
