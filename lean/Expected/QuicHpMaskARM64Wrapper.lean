import Expected.QuicHpMaskARM64SetupReplay
import Expected.QuicHpMaskARM64Link
import Expected.QuicHpMaskARM64Post

namespace Quic.HpMask.ARM64
open Arm64

def preservedRegs (s : State) : List Address :=
  (List.range 11).map fun i => s.readReg64 (.gpr (BitVec.ofNat 5 (19 + i)))

def projectedEntry (profile : Profile) (slide : Address) (s : State) : CtrEntry :=
  let staged := setup s
  let publicEntry : PublicEntry := ⟨s.readReg64 .x0, s.readReg64 .x1, s.readReg64 .x2, s.sp, s.readReg64 .lr⟩
  ⟨profile.call slide publicEntry, staged.sp, memoryBytes staged.mem, preservedRegs staged⟩

def BlLoaded (profile : Profile) (s : State) : Prop :=
  s.pc.toNat % 4 = 0 ∧ s.mem.canExec s.pc 4 = true ∧ s.mem.read32 s.pc = callWord profile

def ExitMappings (profile : Profile) (s : State) : Prop :=
  s.status = .Running ∧ MaskTailLoaded s ∧ copyReady s ∧
  RestoreReady (commitMask s) ∧ RestoreLoaded profile (commitMask s)

def projectsEntry (entry : CtrEntry) (s : State) : Prop :=
  s.pc = entry.call.target ∧ s.readReg64 .lr = entry.call.resume ∧ s.sp = entry.sp ∧
    s.readReg64 .x0 = entry.call.key.address ∧ s.readReg64 .x1 = entry.call.counter.address ∧
    s.readReg64 .x2 = entry.call.input.address ∧ s.readReg64 (.gpr 3) = entry.call.output.address ∧
    memoryBytes s.mem = entry.read ∧ preservedRegs s = entry.saved

def LinkedArgumentsExpected : Prop :=
  ∀ profile slide s,
    (profile = .linuxArm64 ∨ profile = .macosArm64 ∨ profile = .windowsArm64) →
    s.pc = slide + profile.wrapper → SetupReady s →
    projectsEntry (projectedEntry profile slide s)
      (callState (setup s) (slide + profile.ctr))

/-- A projection of the actual linked CTR execution through its ABI return.
  The premise relates the witnessed callee trace to architectural steps from
  the state reached by this exact BL, and to the returned machine state. -/
def LinkedCtrRefines (profile : Profile) (slide : Address) (s : State)
    (exec : CtrEntry → List Observation → CtrExit → Prop) : Prop :=
  let entry := projectedEntry profile slide s
  let p := program profile (slide + profile.wrapper)
  let start := callState (setup s) (slide + profile.ctr)
  projectsEntry entry start →
  ∀ trace exit, exec entry trace exit →
    ∃ returned, StepsUntil p (fun q => q.pc = entry.call.resume) start returned ∧
      projectsExit exit returned ∧ preservedRegs returned = exit.saved ∧ ExitMappings profile returned

/-- Conditional behavior of every wrapper instruction around the linked CTR.
  The entry assumptions explicitly expose the installed-code invariant and
  the well-formed fixed CTR instance at the hand-off. -/
def WrapperExpected : Prop :=
  ∀ profile slide code exec s,
    (profile = .linuxArm64 ∨ profile = .macosArm64 ∨ profile = .windowsArm64) →
    s.status = .Running → s.pc = slide + profile.wrapper → SetupReady s →
    SetupFetchReady profile s → BlLoaded profile (setup s) →
    (let e := projectedEntry profile slide s
     CtrReady profile slide e ∧
     readBlock e.read e.call.key.address = readBlock (memoryBytes s.mem) (s.readReg64 .x0) ∧
     readBlock e.read e.call.counter.address = readBlock (memoryBytes s.mem) (s.readReg64 .x1) ∧
     readBlock e.read (e.call.input.address + 24) = Vector.replicate 16 0) →
    CtrGuarantee profile slide code exec → LinkedCtrRefines profile slide s exec →
    ∃ t, Steps (program profile (slide + profile.wrapper)) s t ∧
      t.status = .Running ∧ t.readReg64 .x0 = 0#64 ∧ t.sp = s.sp ∧
      readBlock (memoryBytes t.mem) (s.readReg64 .x2) =
        block (readBlock (memoryBytes s.mem) (s.readReg64 .x0))
          (readBlock (memoryBytes s.mem) (s.readReg64 .x1))

end Quic.HpMask.ARM64
