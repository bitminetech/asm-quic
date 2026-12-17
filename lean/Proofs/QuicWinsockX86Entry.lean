import Proofs.QuicWinsockX86Native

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

def startupEntry (s : Cpu) : Cpu :=
  startup4 (startup3 (startup2 (startup1 (startup0 s))))

theorem startupMemory (e : Loaded .startup l p s) : Frame .startup p s.mem (startupEntry s).mem := by
  change Frame .startup p s.mem (s.mem.writeSize .q (s.regs.rsp-456-8) (s.rip+7+5+5+5))
  rw [e.sp]
  exact MemoryFrame.word _ _ _ (fun _ lt => .inl (offset_in e.geometry.stackValid e.geometry.callSlot lt))

theorem startupHead (e : Loaded .startup l p s) :
    Segment (engine .startup p) p s (leadPlan p .x86 .startup) (startupEntry s) ∧
      (startupEntry s).rip = p.api := by
  let f := p.frame .x86 .startup
  let t1 := startup0 s
  let t2 := startup1 t1
  let t3 := startup2 t2
  let t4 := startup3 t3
  let t5 := startup4 t4
  have dest : plus p.entry 17 + 5 + 4282 = p.stub := by
    rw [e.linked.actual,l.entryIdentity,e.linked.entry,e.linked.stub]
    change (0x14001f520#64+l.slide)+17 + 5 + 4282 = 0x1400205f0#64+l.slide
    bv_omega
  have slot : p.stub + 6 + 5546 = p.slot := by
    rw [e.linked.stub,e.linked.slot]
    change 0x1400205f0#64+l.slide+6+5546 = 0x140021ba0#64+l.slide
    bv_omega
  have fm := startupMemory e
  have pc0 : s.rip = plus p.entry 0 := by
    simpa [plus] using e.pc
  have ev0 : observe s ⟨.bin .sub .q (.reg .rsp) (.imm 456), 7⟩ = ⟨plus p.entry 0,7,[]⟩ := by
    simp only [observe,pc0]
  have pc1 : t1.rip = plus p.entry 7 := by
    change s.rip+7 = _
    rw [pc0];simp [plus]
  have ev1 : observe t1 ⟨.mov .d (.reg .rcx) (.imm 514), 5⟩ = ⟨plus p.entry 7,5,[]⟩ := by
    simp only [observe,pc1]
  have pc2 : t2.rip = plus p.entry 12 := by
    change t1.rip+5 = _
    rw [pc1];simp [plus, BitVec.add_assoc]
  have ev2 : observe t2 ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ = ⟨plus p.entry 12,5,[]⟩ := by
    simp only [observe,pc2]
  have pc3 : t3.rip = plus p.entry 17 := by
    change t2.rip+5 = _
    rw [pc2];simp [plus, BitVec.add_assoc]
  have callSp : t3.regs.rsp = f := by change s.regs.rsp-456 = _;rw [e.sp];rfl
  have valid : canonical (t3.rip + 5 + 4282) = true := by
    rw [pc3,dest];exact canonicalStub e
  have ev3 : observe t3 ⟨.call (.rel 4282), 5⟩ = ⟨plus p.entry 17,5,[(.write,f-8,8)]⟩ := by
    simp [observe,pc3,callSp]
  have pc4 : t4.rip = p.stub := by
    change t3.rip + 5 + 4282 = _
    rw [pc3];exact dest
  have ev4 : observe t4 ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5546})), 6⟩ = ⟨plus p.stub 0,6,[(.read,p.slot,8)]⟩ := by
    change (⟨t4.rip,6,[(.read,t4.rip+6+5546,8)]⟩ : Event) = _
    rw [pc4,slot];simp [plus]
  have api : t5.rip = p.api := by
    change t4.mem.readSize .q (t4.rip+6+5546) = _
    rw [pc4,slot];exact e.slotValue (t := t4) fm
  have gate : canonical (t4.mem.readSize .q (t4.rip+6+5546)) = true :=
    by change canonical t5.rip = true;rw [api];exact e.canonicalApi
  refine ⟨?_,api⟩
  simp only [leadPlan]
  refine congrStep (bodyStep (t := s) e (MemoryFrame.refl _ _) 0 7 (by decide) (by decide) (by decide)
    ⟨.bin .sub .q (.reg .rsp) (.imm 456), 7⟩ (by rfl) pc0 e.live ?_) ev0
  rw [startup0_eq s e.live]
  refine congrStep (bodyStep (t := t1) e (MemoryFrame.refl _ _) 7 5 (by decide) (by decide) (by decide)
    ⟨.mov .d (.reg .rcx) (.imm 514), 5⟩ (by rfl) pc1 e.live ?_) ev1
  rw [startup1_eq t1 e.live]
  refine congrStep (bodyStep (t := t2) e (MemoryFrame.refl _ _) 12 5 (by decide) (by decide) (by decide)
    ⟨.lea .q .rdx {base := some .rsp, disp := 32}, 5⟩ (by rfl) pc2 e.live ?_) ev2
  rw [startup2_eq t2 e.live]
  refine congrStep (bodyStep (t := t3) e (MemoryFrame.refl _ _) 17 5 (by decide) (by decide) (by decide)
    ⟨.call (.rel 4282), 5⟩ (by rfl) pc3 e.live ?_) ev3
  rw [startup3_eq t3 e.live valid]
  refine congrStep (bridgeStep (t := t4) e fm
    ⟨.jmp (.indirect (.mem {ripRel := true, disp := 5546})), 6⟩ (by rfl) pc4 e.live ?_) ev4
  rw [startup4_eq t4 e.live gate]
  exact .stop _ (.inl api)

end Quic.Winsock.X86_64
