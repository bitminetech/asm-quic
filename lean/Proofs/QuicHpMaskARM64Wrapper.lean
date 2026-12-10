import Expected.QuicHpMaskARM64Wrapper
import Proofs.QuicHpMaskARM64SetupReplay
import Proofs.QuicHpMaskARM64Link
import Proofs.QuicHpMaskARM64Post

namespace Quic.HpMask.ARM64
open Arm64

private theorem append_steps {p : Program} {a b c : State} (first : Steps p a b)
    (rest : Steps p b c) : Steps p a c := by
  induction first with
  | refl => exact rest
  | step step _ ih => exact Steps.step step (ih rest)

private theorem until_steps {p : Program} {stop : State → Prop} {a b : State}
    (trace : StepsUntil p stop a b) : Steps p a b := by
  induction trace with
  | refl => exact Steps.refl _
  | step _ step _ ih => exact Steps.step step ih

private theorem preservedMask (a b : State) (saved : preservedRegs a = preservedRegs b) :
    a.readReg64 (.gpr 20) = b.readReg64 (.gpr 20) := by
  have index := congrArg (fun x : List Address => x[1]?) saved
  exact Option.some.inj index

private theorem preserveAcrossBL (s : State) (target : Address) :
    preservedRegs (callState s target) = preservedRegs s := by
  simp only [preservedRegs, List.map_eq_map_iff]
  intro i inside
  have lt : i < 11 := List.mem_range.mp inside
  have ne : BitVec.ofNat 5 (19 + i) ≠ 30#5 := by
    intro eq
    have nat := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : 19 + i < 2^5)] at nat
    change 19 + i = 30 at nat
    omega
  simp [callState, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, ne]

private theorem regAcrossBL (s : State) (target : Address) (r : BitVec 5) (different : r ≠ 30#5) :
    (callState s target).readReg64 (.gpr r) = s.readReg64 (.gpr r) := by
  simp [callState, State.setPC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write, different]

private theorem beforeBL (e : CtrEntry) (s : State) (resume : s.pc + 4#64 = e.call.resume)
    (sp : s.sp = e.sp) (x0 : s.readReg64 .x0 = e.call.key.address)
    (x1 : s.readReg64 .x1 = e.call.counter.address) (x2 : s.readReg64 .x2 = e.call.input.address)
    (x3 : s.readReg64 (.gpr 3) = e.call.output.address)
    (mem : memoryBytes s.mem = e.read) (saved : preservedRegs s = e.saved) :
    projectsEntry e (callState s e.call.target) := by
  have lr : (callState s e.call.target).readReg64 .lr = s.pc + 4#64 := by
    simp [callState, State.readReg64, State.writeReg64, State.setPC, RegFile.read, RegFile.write]
  exact ⟨rfl, lr.trans resume, sp, (regAcrossBL _ _ 0 (by decide)).trans x0,
    (regAcrossBL _ _ 1 (by decide)).trans x1, (regAcrossBL _ _ 2 (by decide)).trans x2,
    (regAcrossBL _ _ 3 (by decide)).trans x3, mem, (preserveAcrossBL _ _).trans saved⟩

theorem linked_arguments : LinkedArgumentsExpected := by
  intro profile slide s supported pc ready
  have stages := setup_effect s ready
  obtain ⟨_, stagePC, _, x0, x1, x2, x3, _, _⟩ := stages
  let e := projectedEntry profile slide s
  have resume : (setup s).pc + 4#64 = e.call.resume := by
    rw [stagePC, pc]
    rcases supported with rfl | rfl | rfl <;>
      simp [e, projectedEntry, Profile.call, Profile.callOffset, Profile.callSize, BitVec.add_assoc]
  have counter : (setup s).readReg64 .x1 = e.call.counter.address := by
    rcases supported with rfl | rfl | rfl <;>
      simpa only [e, projectedEntry, Profile.call, Profile.scratch, Profile.frame, Profile.listOffset] using x1
  have input : (setup s).readReg64 .x2 = e.call.input.address := by
    rcases supported with rfl | rfl | rfl <;>
      simpa only [e, projectedEntry, Profile.call, Profile.scratch, Profile.frame, Profile.listOffset] using x2
  have output : (setup s).readReg64 (.gpr 3) = e.call.output.address := by
    rcases supported with rfl | rfl | rfl <;>
      simpa only [e, projectedEntry, Profile.call, Profile.scratch, Profile.frame, Profile.listOffset] using x3
  exact beforeBL e (setup s) resume rfl x0 counter input output rfl rfl

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem arm64_wrapper : WrapperExpected := by
  intro profile slide code exec s supported running initialPC ready loaded bl
    callReady guarantee refinement
  let entry := projectedEntry profile slide s
  obtain ⟨ctrReady, keyBytes, counterBytes, zeroBytes⟩ := callReady
  obtain ⟨trace, exit, ran⟩ := guarantee.finishes entry ctrReady
  obtain ⟨returned, calleeTrace, projected, saved, environment⟩ :=
    refinement (linked_arguments profile slide s supported initialPC ready) trace exit ran
  have callResult := guarantee.result entry trace exit ctrReady ran
  have setupFacts := setup_effect s ready
  have setupPC : (setup s).pc = slide + profile.wrapper + 108#64 :=
    setupFacts.2.1.trans (congrArg (· + 108#64) initialPC)
  have setupRunning : (setup s).status = .Running := setupFacts.2.2.1.trans running
  obtain ⟨aligned, executable, word⟩ := bl
  have leading := setup_replay profile (slide + profile.wrapper) s running ready loaded
  have branch := linked_call profile slide (setup s) supported setupRunning setupPC aligned executable word
  have stackAbove : profile.stackAbove = 0 := by
    rcases supported with rfl | rfl | rfl <;> rfl
  have exitStack : exit.sp = entry.sp := by
    simpa [stackAbove] using callResult.2.1
  have returnedStack : returned.sp = s.sp - 192#64 :=
    projected.2.1.trans (exitStack.trans setupFacts.1)
  have outputPtr : returned.sp + 64#64 = entry.call.output.address + 24 := by
    rw [returnedStack]
    rcases supported with rfl | rfl | rfl <;>
      simp [entry, projectedEntry, Profile.call, Profile.scratch, Profile.listOffset, Profile.frame,
        BitVec.add_assoc]
  have maskRegister : returned.readReg64 (.gpr 20) = s.readReg64 .x2 :=
    (preservedMask _ _ (saved.trans callResult.2.2.2.1)).trans setupFacts.2.2.2.2.2.2.2.1
  obtain ⟨returnRunning, tailLoaded, copyReady, returnReady, returnLoaded⟩ := environment
  obtain ⟨tail, success, finalRunning, maskOut⟩ :=
    finish_after_ctr profile slide (slide + profile.wrapper) code exec entry trace exit
      (readBlock (memoryBytes s.mem) (s.readReg64 .x0))
      (readBlock (memoryBytes s.mem) (s.readReg64 .x1)) returned guarantee ctrReady ran
      keyBytes counterBytes zeroBytes projected outputPtr returnRunning tailLoaded copyReady returnReady returnLoaded
  have copySP := (commit_mask returned (fun _ => copyReady)).2.1
  have restoreSP := (restore_effect (commitMask returned) returnReady).2.2.1
  have finalSP : (finish returned).sp = s.sp := by
    change (restore (commitMask returned)).sp = s.sp
    rw [restoreSP, copySP, returnedStack, BitVec.sub_add_cancel]
  refine ⟨finish returned, append_steps leading (Steps.step branch (append_steps (until_steps calleeTrace) tail)),
    finalRunning, success, finalSP, ?_⟩
  rwa [maskRegister] at maskOut

end Quic.HpMask.ARM64
