import Expected.QuicHpMaskX86_64Wrapper
import Proofs.QuicHpMaskX86_64Replay
import Proofs.QuicHpMaskX86_64Output
import Proofs.QuicHpMaskComposition

namespace Quic.HpMask.X86_64
open X86

private theorem baseEqAdd (a b : Address) : a = a + b ↔ b = 0#64 := by
  constructor
  · intro eq
    have add : a + 0#64 = a + b := by simpa only [BitVec.add_zero] using eq
    exact ((BitVec.add_right_inj a).mp add).symm
  · intro eq
    simp [eq]

private theorem readWrite (m : Mem) (a b : Address) (v : BitVec 8) :
    (m.write a v).read b = if b = a then v else m.read b := by
  by_cases eq : b = a
  · subst b
    simp
  · simp [eq]

-- Bit-level read identity adapted from Proofs.QuicTlsHashX86_64Execute.
private theorem readNBit (m : Mem) (a : Address) (n byte i : Nat)
    (within : byte < n) (bit : i < 8) (word : 8 * byte + i < 64) :
    (m.readN a n).getLsbD (8 * byte + i) = (m.read (a + BitVec.ofNat 64 byte)).getLsbD i := by
  induction n generalizing a byte with
  | zero => omega
  | succ n ih =>
    rw [Mem.readN, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    cases byte with
    | zero => simp [bit, show i < 64 by omega]
    | succ byte =>
      have ge : ¬8 * (byte + 1) + i < 8 := by omega
      have sub : 8 * (byte + 1) + i - 8 = 8 * byte + i := by omega
      simp only [word, decide_true, ge, decide_false, Bool.not_false, Bool.true_and, sub,
        BitVec.getLsbD_of_ge (m.read a) _ (by omega : 8 ≤ 8 * (byte + 1) + i), Bool.or_false]
      rw [ih _ _ (by omega) (by omega), BitVec.add_assoc, show (1 : Address) = BitVec.ofNat 64 1 from rfl,
        ← BitVec.ofNat_add, Nat.add_comm 1 byte]

private theorem writtenByte (m : Mem) (p v : Address) (byte : Nat) (within : byte < 8) :
    (m.writeN p v 8).read (p + BitVec.ofNat 64 byte) = (v >>> (8 * byte)).setWidth 8 := by
  have values : byte = 0 ∨ byte = 1 ∨ byte = 2 ∨ byte = 3 ∨ byte = 4 ∨ byte = 5 ∨
      byte = 6 ∨ byte = 7 := by omega
  rcases values with eq | eq | eq | eq | eq | eq | eq | eq <;>
    simp [eq, Mem.writeN, readWrite, BitVec.add_assoc, baseEqAdd, ← BitVec.shiftRight_add]

private theorem pushedWord (m : Mem) (p v : Address) : (m.writeSize .q p v).readSize .q p = v := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h : 8 * (i / 8) + i % 8 = i := by omega
  have byte : i / 8 < 8 := by omega
  change ((m.writeN p v 8).readN p 8).getLsbD i = v.getLsbD i
  calc
    _ = ((m.writeN p v 8).readN p 8).getLsbD (8 * (i / 8) + i % 8) := by rw [h]
    _ = _ := by
      rw [readNBit _ _ 8 _ _ byte (by omega) (by omega), writtenByte _ _ _ _ byte,
        BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight]
      simp [show i % 8 < 8 by omega, h]

private theorem pushFields (s : Cpu) (returnPC : Address) :
    let t := s.push .q returnPC
    t.regs.rsp = s.regs.rsp - 8#64 ∧ t.mem.readSize .q t.regs.rsp = returnPC ∧
    t.regs.rdi = s.regs.rdi ∧ t.regs.rsi = s.regs.rsi ∧
    t.regs.rdx = s.regs.rdx ∧ t.regs.rcx = s.regs.rcx ∧ savedRegs t = savedRegs s := by
  simp [Cpu.push, Cpu.writeMem, Cpu.setReg, Regs.get, Regs.set, Size.bytes, Value.writeView,
    savedRegs, pushedWord]

theorem linked_arguments : LinkedArgumentsExpected := by
  intro profile slide s supported run
  have staged := setup_registers s run
  obtain ⟨key, counter, input, output, _, _, _, _, _⟩ := staged
  let e := projectedEntry profile slide s
  obtain ⟨_, returnSlot, x0, x1, x2, x3, saved⟩ := pushFields (setup s) e.call.resume
  have ctrPtr : (setup s).regs.rsi = e.call.counter.address := by
    rcases supported with rfl | rfl | rfl <;>
      simpa [e, projectedEntry, Profile.call, Profile.scratch, Profile.frame, Profile.listOffset,
        BitVec.sub_eq_add_neg, BitVec.add_assoc] using counter
  have inPtr : (setup s).regs.rdx = e.call.input.address := by
    rcases supported with rfl | rfl | rfl <;>
      simpa [e, projectedEntry, Profile.call, Profile.scratch, Profile.frame, Profile.listOffset,
        BitVec.sub_eq_add_neg, BitVec.add_assoc] using input
  have outPtr : (setup s).regs.rcx = e.call.output.address := by
    rcases supported with rfl | rfl | rfl <;>
      simpa [e, projectedEntry, Profile.call, Profile.scratch, Profile.frame, Profile.listOffset,
        BitVec.sub_eq_add_neg, BitVec.add_assoc] using output
  exact ⟨rfl, rfl, returnSlot, x0.trans key, x1.trans ctrPtr, x2.trans inPtr, x3.trans outPtr, rfl, saved⟩

private theorem appendReplay {profile : Profile} {base : Val} {a b c : Cpu} {n m : Nat}
    (first : Replay profile base a n b) (rest : Replay profile base b m c) :
    Replay profile base a (n + m) c := by
  induction first with
  | done => simpa using rest
  | step live fetched _ ih =>
    rw [Nat.succ_add]
    exact Replay.step live fetched (ih rest)

private theorem callEffective (profile : Profile) (slide : Address) (s : Cpu)
    (supported : X86Profile profile) (live : s.ms = none) (atEntry : s.rip = slide + profile.wrapper)
    (targetOK : canonical (slide + profile.ctr) = true) :
    step (callInstr profile) (setup s) = atCallee profile slide s := by
  have stages := setup_registers s live
  have setupPC : (setup s).rip = slide + profile.wrapper + 107#64 := by
    rw [stages.2.2.2.2.2.2.1, atEntry]
    rfl
  have ret : (setup s).rip + 5#64 = (projectedEntry profile slide s).call.resume := by
    rw [setupPC, BitVec.add_assoc]
    rcases supported with rfl | rfl | rfl <;> rfl
  have target : (setup s).rip + 5#64 + callDisplacement profile = slide + profile.ctr := by
    rw [setupPC]
    rcases supported with rfl | rfl | rfl <;>
      simp [Profile.wrapper, Profile.ctr, callDisplacement, BitVec.add_assoc]
  have active := stages.2.2.2.2.2.2.2.1
  have call := call_step profile (setup s) active (target ▸ targetOK)
  rw [target, ret] at call
  exact call

private theorem rbp_of_saved (a b : Cpu) (same : savedRegs a = savedRegs b) :
    a.regs.rbp = b.regs.rbp := by
  have atSlot := congrArg (fun list : List Address => list[1]?) same
  exact Option.some.inj atSlot

set_option maxRecDepth 20000 in
set_option maxHeartbeats 5000000 in
theorem x86_wrapper : WrapperExpected := by
  intro profile slide code exec calleeExec s supported live atEntry install loadCall targetOK
    callReady guarantee refinement
  let e := projectedEntry profile slide s
  obtain ⟨ctrReady, keyBytes, counterBytes, zeroBytes⟩ := callReady
  obtain ⟨trace, exit, ran⟩ := guarantee.finishes e ctrReady
  obtain ⟨returned, callee, returnedView, environment⟩ :=
    refinement (linked_arguments profile slide s supported live) trace exit ran
  obtain ⟨_, returnedSP, returnedResult, returnedMemory, returnedRegs⟩ := returnedView
  obtain ⟨returnLive, canonicalBranch, canonicalReturn, returnLoaded⟩ := environment
  obtain ⟨ok, computed⟩ := ctr_mask _ _ _ _ e trace exit _ _
    guarantee ctrReady ran keyBytes counterBytes zeroBytes
  have success : returned.regs.rax = 0#64 := returnedResult.trans ok
  have exactReturn := guarantee.result e trace exit ctrReady ran
  have above : profile.stackAbove = 8 := by rcases supported with rfl | rfl | rfl <;> rfl
  have stack : returned.regs.rsp = s.regs.rsp - 184#64 := by
    have stageSP := (setup_registers s live).2.2.2.2.2.1
    have pushSP : e.sp = (setup s).regs.rsp - 8#64 := (pushFields (setup s) e.call.resume).1
    rw [returnedSP, exactReturn.2.1, above, pushSP, BitVec.sub_add_cancel, stageSP]
    rfl
  have outputPtr : returned.regs.rsp + 96#64 = e.call.output.address + 24 := by
    rw [stack]
    rcases supported with rfl | rfl | rfl <;>
      simp [e, projectedEntry, Profile.call, Profile.scratch, Profile.frame, Profile.listOffset,
        BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have maskPtr : returned.regs.rbp = s.regs.rdx :=
    (rbp_of_saved returned (setup s) (returnedRegs.trans exactReturn.2.2.2.1)).trans
      (setup_registers s live).2.2.2.2.1
  have start := setup_fetched profile (slide + profile.wrapper) s live install
  have call := callEffective profile slide s supported live atEntry targetOK
  have afterSetup := (setup_registers s live).2.2.2.2.2.2.2.1
  have beforeCtr : Replay profile (slide + profile.wrapper) s (staging.length + 1) (atCallee profile slide s) :=
    appendReplay start (Replay.step afterSetup loadCall (call ▸ Replay.done _))
  have post := finish_fetched profile (slide + profile.wrapper) returned returnLive canonicalBranch
    canonicalReturn returnLoaded
  obtain ⟨_, committedSP, committedStatus, committedLive, _⟩ := commit_mask returned returnLive canonicalBranch
  obtain ⟨_, finishSP, finishMemory, finishLive, finishStatus, _⟩ :=
    restore_effect (commitMask returned) committedLive canonicalReturn
  have finalSP : (finish returned).regs.rsp = s.regs.rsp + 8#64 := by
    change (restore (commitMask returned)).regs.rsp = _
    rw [finishSP, committedSP, stack, BitVec.sub_eq_add_neg, BitVec.add_assoc]
    rfl
  refine ⟨returned, trace, finish returned, beforeCtr, callee, post, finishLive,
    finishStatus.trans (committedStatus.trans success), finalSP, ?_⟩
  change readBlock (memoryBytes (restore (commitMask returned)).mem) s.regs.rdx = _
  rw [finishMemory, ← maskPtr, copied_bytes returned returnLive canonicalBranch success, returnedMemory, outputPtr]
  exact computed

end Quic.HpMask.X86_64
