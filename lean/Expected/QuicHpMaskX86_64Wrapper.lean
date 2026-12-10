import Expected.QuicHpMaskX86_64Output

namespace Quic.HpMask.X86_64
open X86

def savedRegs (s : Cpu) : List Address :=
  [s.regs.rbx, s.regs.rbp, s.regs.r12, s.regs.r13, s.regs.r14, s.regs.r15]

def projectedEntry (profile : Profile) (slide : Address) (s : Cpu) : CtrEntry :=
  let staged := setup s
  let call := profile.call slide
    ⟨s.regs.rdi, s.regs.rsi, s.regs.rdx, s.regs.rsp, s.mem.readSize .q s.regs.rsp⟩
  let called := staged.push .q call.resume
  ⟨call, called.regs.rsp, memoryBytes called.mem, savedRegs staged⟩

def callInstr (profile : Profile) : Instr := ⟨.call (.rel (callDisplacement profile)), 5⟩

def atCallee (profile : Profile) (slide : Address) (s : Cpu) : Cpu :=
  let e := projectedEntry profile slide s
  ((setup s).push .q e.call.resume).setRip e.call.target

def projectsEntry (e : CtrEntry) (s : Cpu) : Prop :=
  s.rip = e.call.target ∧ s.regs.rsp = e.sp ∧ s.mem.readSize .q e.sp = e.call.resume ∧
    s.regs.rdi = e.call.key.address ∧ s.regs.rsi = e.call.counter.address ∧
    s.regs.rdx = e.call.input.address ∧ s.regs.rcx = e.call.output.address ∧
    memoryBytes s.mem = e.read ∧ savedRegs s = e.saved

def projectsExit (exit : CtrExit) (s : Cpu) : Prop :=
  s.rip = exit.pc ∧ s.regs.rsp = exit.sp ∧ s.regs.rax = exit.status ∧
    memoryBytes s.mem = exit.read ∧ savedRegs s = exit.saved

def X86Profile (profile : Profile) : Prop :=
  profile = .linuxX86 ∨ profile = .macosX86 ∨ profile = .windowsX86

def LinkedArgumentsExpected : Prop :=
  ∀ profile slide s, X86Profile profile → s.ms = none →
    projectsEntry (projectedEntry profile slide s) (atCallee profile slide s)

def FinishMappings (profile : Profile) (base : Address) (s : Cpu) : Prop :=
  s.ms = none ∧ canonical (s.rip + 23#64) = true ∧
    canonical ((commitMask s).mem.readSize .q ((commitMask s).regs.rsp + 184#64)) = true ∧
    SequenceLoaded profile base (finishing s) s

/-- Transfer of the actual linked CTR execution to and from the architectural
  states at this CALL and its return site. The audited callee execution
  relation extends beyond the wrapper's bounded decoder. -/
def LinkedCtrRefines (profile : Profile) (slide : Address) (s : Cpu)
    (exec : CtrEntry → List Observation → CtrExit → Prop)
    (calleeExec : Cpu → List Observation → Cpu → Prop) : Prop :=
  let e := projectedEntry profile slide s
  let entered := atCallee profile slide s
  projectsEntry e entered →
  ∀ trace exit, exec e trace exit →
    ∃ returned, calleeExec entered trace returned ∧ projectsExit exit returned ∧
      FinishMappings profile (slide + profile.wrapper) returned

def WrapperExpected : Prop :=
  ∀ profile slide code exec calleeExec s, X86Profile profile →
    s.ms = none → s.rip = slide + profile.wrapper →
    SequenceLoaded profile (slide + profile.wrapper) staging s →
    fetch profile (slide + profile.wrapper) (setup s) = some (callInstr profile) →
    canonical (slide + profile.ctr) = true →
    (let e := projectedEntry profile slide s
     CtrReady profile slide e ∧
     readBlock e.read e.call.key.address = readBlock (memoryBytes s.mem) s.regs.rdi ∧
     readBlock e.read e.call.counter.address = readBlock (memoryBytes s.mem) s.regs.rsi ∧
     readBlock e.read (e.call.input.address + 24) = Vector.replicate 16 0) →
    CtrGuarantee profile slide code exec → LinkedCtrRefines profile slide s exec calleeExec →
    ∃ returned trace final,
      Replay profile (slide + profile.wrapper) s (staging.length + 1) (atCallee profile slide s) ∧
      calleeExec (atCallee profile slide s) trace returned ∧
      Replay profile (slide + profile.wrapper) returned (finishing returned).length final ∧
      final.ms = none ∧ final.regs.rax = 0#64 ∧ final.regs.rsp = s.regs.rsp + 8#64 ∧
      readBlock (memoryBytes final.mem) s.regs.rdx =
        block (readBlock (memoryBytes s.mem) s.regs.rdi) (readBlock (memoryBytes s.mem) s.regs.rsi)

end Quic.HpMask.X86_64
