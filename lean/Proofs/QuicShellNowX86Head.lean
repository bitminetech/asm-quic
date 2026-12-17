import Proofs.QuicShellNowX86Native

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

set_option linter.unusedSimpArgs false

def counterEntry (s : Cpu) : Cpu :=
  op3 (op2 (op1 (op0 s)))

theorem counterPath (e : Loaded l p s) :
    Segment (engine p) p s (leadPlan p .x86) (counterEntry s) ∧
    (counterEntry s).rip = p.api .counter ∧
    Native .counter p (counterEntry s) ∧ Frame p s.mem (counterEntry s).mem := by
  let f := p.frame .x86
  have g := e.geometry
  let t1 := op0 s
  let t2 := op1 t1
  let t3 := op2 t2
  let t4 := op3 t3
  have dest : plus p.entry 9 + 5 + 3954 = p.stub .counter := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.stub]
    change (0x14001f650#64+l.slide)+9 + 5 + 3954 = 0x1400205d0#64+l.slide
    bv_omega
  have slot : p.stub .counter + 6 + 5498 = p.slot .counter := by
    rw [e.linked.stub,e.linked.slot]
    change 0x1400205d0#64+l.slide+6+5498 = 0x140021b50#64+l.slide
    bv_omega
  have callSp : t2.regs.rsp = f := by
    change s.regs.rsp-56 = _
    rw [e.sp];rfl
  have fr : Frame p s.mem t2.mem := MemoryFrame.refl _ _
  have fm : Frame p s.mem t4.mem := by
    change Frame p s.mem (t2.mem.writeSize .q (t2.regs.rsp-8) (t2.rip+5))
    rw [callSp]
    exact MemoryFrame.trans fr (MemoryFrame.word _ _ _ fun _ h =>
      .inl (offset_in g.stackValid g.callSlot h))
  have pc0 : s.rip = plus p.entry 0 := by
    simpa [plus] using e.pc
  have ev0 : observe s ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩ = ⟨plus p.entry 0,4,[]⟩ := by
    simp only [observe,pc0]
  have pc1 : t1.rip = plus p.entry 4 := by
    change s.rip+4 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have ev1 : observe t1 ⟨.lea .q .rcx {base := some .rsp, disp := 32}, 5⟩ = ⟨plus p.entry 4,5,[]⟩ := by
    simp only [observe,pc1]
  have pc2 : t2.rip = plus p.entry 9 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have valid : canonical (t2.rip + 5 + 3954) = true := by
    rw [pc2,dest];exact canonicalStub .counter e
  have ev2 : observe t2 ⟨.call (.rel 3954), 5⟩ = ⟨plus p.entry 9,5,[(.write,f-8,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,pc2,callSp]
  have pc3 : t3.rip = p.stub .counter := by
    change t2.rip + 5 + 3954 = _
    rw [pc2];exact dest
  have ev3 : observe t3 ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5498})), 6⟩ = ⟨plus (p.stub .counter) 0,6,[(.read,p.slot .counter,8)]⟩ := by
    change (⟨t3.rip,6,[(.read,t3.rip+6+5498,8)]⟩ : Event) = _
    rw [pc3,slot];simp [plus]
  have api : t4.rip = p.api .counter := by
    change t3.mem.readSize .q (t3.rip+6+5498) = _
    rw [pc3,slot];exact e.slotValue .counter (t := t3) fm
  have gate : canonical (t3.mem.readSize .q (t3.rip+6+5498)) = true := by
    change canonical t4.rip = true
    rw [api];exact e.canonicalApi .counter
  have ret : t4.mem.readSize .q (f-8) = plus p.entry 14 := by
    change (t2.mem.writeSize .q (t2.regs.rsp-8) (t2.rip+5)).readSize .q (f-8) = _
    rw [callSp,Quic.DerIntGet.X86_64.readWordWrite,pc2];simp [plus,BitVec.add_assoc]
  have buf : t4.regs.rcx = buffer .counter p := congrArg (· + 32) callSp
  refine ⟨?_,api,⟨e.live,e.df,congrArg (· - 8) callSp,alignedFrame g,ret,?_,buf,?_⟩,fm⟩
  case refine_2 => simpa [plus] using g.room 0 32 (by decide) (by decide)
  case refine_3 => erw [buf];exact bufferRoom .counter g
  simp only [leadPlan]
  refine congrStep (bodyStep (t := s) e fr 0 4 (by decide) (by decide) (by decide)
    ⟨.bin .sub .q (.reg .rsp) (.imm 56), 4⟩ (by rfl) pc0 e.live ?_) ev0
  rw [op0_eq s e.live]
  refine congrStep (bodyStep (t := t1) e fr 4 5 (by decide) (by decide) (by decide)
    ⟨.lea .q .rcx {base := some .rsp, disp := 32}, 5⟩ (by rfl) pc1 e.live ?_) ev1
  rw [op1_eq t1 e.live]
  refine congrStep (bodyStep (t := t2) e fr 9 5 (by decide) (by decide) (by decide)
    ⟨.call (.rel 3954), 5⟩ (by rfl) pc2 e.live ?_) ev2
  rw [op2_eq t2 e.live valid]
  refine congrStep (bridgeStep .counter (t := t3) e fm
    ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5498})), 6⟩ (by rfl) pc3 e.live ?_) ev3
  rw [op3_eq t3 e.live gate]
  exact .stop _ (.inr ⟨.counter,api⟩)

def frequencyEntry (s : Cpu) : Cpu :=
  op6 (op5 (op4 s))

theorem frequencyPath (e : Loaded l p s) {v : Cpu} {ticks : Address}
    (reply : Reply .counter p (counterEntry s) ticks v)
    (ready : Native .counter p (counterEntry s)) (fr : Frame p s.mem v.mem) :
    Segment (engine p) p v (middlePlan p .x86) (frequencyEntry v) ∧
    (frequencyEntry v).rip = p.api .frequency ∧
    Native .frequency p (frequencyEntry v) ∧ Frame p s.mem (frequencyEntry v).mem := by
  let f := p.frame .x86
  have g := e.geometry
  let t1 := op4 v
  let t2 := op5 t1
  let t3 := op6 t2
  have dest : plus p.entry 19 + 5 + 3960 = p.stub .frequency := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.stub]
    change (0x14001f650#64+l.slide)+19 + 5 + 3960 = 0x1400205e0#64+l.slide
    bv_omega
  have slot : p.stub .frequency + 6 + 5490 = p.slot .frequency := by
    rw [e.linked.stub,e.linked.slot]
    change 0x1400205e0#64+l.slide+6+5490 = 0x140021b58#64+l.slide
    bv_omega
  have start : v.rip = plus p.entry 14 := by
    rw [reply.pc,ready.2.2.1];exact ready.2.2.2.2.1
  have callSp : t1.regs.rsp = f := by
    change v.regs.rsp = _
    rw [reply.sp,ready.2.2.1];exact BitVec.sub_add_cancel _ _
  have fm : Frame p s.mem t3.mem := by
    change Frame p s.mem (t1.mem.writeSize .q (t1.regs.rsp-8) (t1.rip+5))
    rw [callSp]
    exact MemoryFrame.trans fr (MemoryFrame.word _ _ _ fun _ h =>
      .inl (offset_in g.stackValid g.callSlot h))
  have pc0 : v.rip = plus p.entry 14 := by
    exact start
  have ev0 : observe v ⟨.lea .q .rcx {base := some .rsp, disp := 40}, 5⟩ = ⟨plus p.entry 14,5,[]⟩ := by
    simp only [observe,pc0]
  have pc1 : t1.rip = plus p.entry 19 := by
    change v.rip+5 = _
    rw [pc0];simp [plus, BitVec.add_assoc]
  have valid : canonical (t1.rip + 5 + 3960) = true := by
    rw [pc1,dest];exact canonicalStub .frequency e
  have ev1 : observe t1 ⟨.call (.rel 3960), 5⟩ = ⟨plus p.entry 19,5,[(.write,f-8,8)]⟩ := by
    simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,pc1,callSp]
  have pc2 : t2.rip = p.stub .frequency := by
    change t1.rip + 5 + 3960 = _
    rw [pc1];exact dest
  have ev2 : observe t2 ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5490})), 6⟩ = ⟨plus (p.stub .frequency) 0,6,[(.read,p.slot .frequency,8)]⟩ := by
    change (⟨t2.rip,6,[(.read,t2.rip+6+5490,8)]⟩ : Event) = _
    rw [pc2,slot];simp [plus]
  have api : t3.rip = p.api .frequency := by
    change t2.mem.readSize .q (t2.rip+6+5490) = _
    rw [pc2,slot];exact e.slotValue .frequency (t := t2) fm
  have gate : canonical (t2.mem.readSize .q (t2.rip+6+5490)) = true := by
    change canonical t3.rip = true
    rw [api];exact e.canonicalApi .frequency
  have ret : t3.mem.readSize .q (f-8) = plus p.entry 24 := by
    change (t1.mem.writeSize .q (t1.regs.rsp-8) (t1.rip+5)).readSize .q (f-8) = _
    rw [callSp,Quic.DerIntGet.X86_64.readWordWrite,pc1];simp [plus,BitVec.add_assoc]
  have buf : t3.regs.rcx = buffer .frequency p := congrArg (· + 40) callSp
  refine ⟨?_,api,⟨reply.live,reply.keep.2.2.2.2.2.2.1,congrArg (· - 8) callSp,alignedFrame g,ret,?_,buf,?_⟩,fm⟩
  case refine_2 => simpa [plus] using g.room 0 32 (by decide) (by decide)
  case refine_3 => erw [buf];exact bufferRoom .frequency g
  simp only [middlePlan]
  refine congrStep (bodyStep (t := v) e fr 14 5 (by decide) (by decide) (by decide)
    ⟨.lea .q .rcx {base := some .rsp, disp := 40}, 5⟩ (by rfl) pc0 reply.live ?_) ev0
  rw [op4_eq v reply.live]
  refine congrStep (bodyStep (t := t1) e fr 19 5 (by decide) (by decide) (by decide)
    ⟨.call (.rel 3960), 5⟩ (by rfl) pc1 reply.live ?_) ev1
  rw [op5_eq t1 reply.live valid]
  refine congrStep (bridgeStep .frequency (t := t2) e fm
    ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5490})), 6⟩ (by rfl) pc2 reply.live ?_) ev2
  rw [op6_eq t2 reply.live gate]
  exact .stop _ (.inr ⟨.frequency,api⟩)


end Quic.ShellNow.X86_64
