import Proofs.QuicCidPutX86Memory

namespace Quic.CidPut.X86_64
open X86 Contract Quic.Baseline
open Quic.Copy (address Inside Copied)
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 1500000

private theorem repeatStep (s : Cpu) (live : s.ms = none) (df : s.flags.df = false)
    (nonzero : s.regs.rcx ≠ 0) :
    step moveByte s = { s with
      regs := { s.regs with rcx := s.regs.rcx - 1, rsi := s.regs.rsi + 1, rdi := s.regs.rdi + 1 }
      mem := s.mem.write s.regs.rdi (s.mem.read s.regs.rsi) } := by
  have applies : repApplies .rep .movs = true := by decide
  have nz : s.regs.rcx ≠ 0#64 := nonzero
  simp [moveByte, step, Cpu.stopped, live, df, nz, beq_iff_eq, Op.lockIllegal,
    applies, RepPrefix.terminates, stringIter, Cpu.readMem, Cpu.writeMem, Cpu.setRip, Cpu.setReg,
    Regs.get, Regs.set, Value.writeView, Size.bytes,
    Mem.readSize, Mem.readN, Mem.writeSize, Mem.writeN]

private theorem emptyStep (s : Cpu) (live : s.ms = none) (zero : s.regs.rcx = 0) :
    step moveByte s = { s with rip := address s.rip 2 } := by
  apply step_repstrop_rcx_zero
  · exact live
  · rfl
  · exact zero

private theorem returnStep (s : Cpu) (live : s.ms = none)
    (canonicalTarget : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step leave s = {s with rip := s.mem.readSize .q s.regs.rsp, regs := {s.regs with rsp := s.regs.rsp + 8}} := by
  simp [leave, step, Cpu.stopped, Cpu.setReg, Cpu.readMem,
    Regs.get, Regs.set, canonicalTarget, Value.writeView, live]


theorem copyDestinationFit (p : Public) {os : OS} (g : EntryGeometry os.profile p) :
    (address p.dst 8).toNat + p.count ≤ 2^64 := by
  have count : p.count ≤ 20 := g.countBound
  have fit : p.dst.toNat + 32 ≤ 2^64 := g.dstValid
  rw [Quic.Copy.address_toNat _ _ (by omega)]
  omega

theorem copyInside (p : Public) {os : OS} (g : EntryGeometry os.profile p)
    {done : Nat} (bound : done ≤ p.count) {a : Val}
    (written : Inside (address p.dst 8) done a) : Inside p.dst 32 a := by
  have count : p.count ≤ 20 := g.countBound
  have fit : p.dst.toNat + 32 ≤ 2^64 := g.dstValid
  unfold Inside at *
  rw [Quic.Copy.address_toNat _ _ (by omega)] at written
  omega

private theorem imageAtPrefix {os : OS} {load : Load os.profile} {s : State} (h : Entry load s)
    {now : Cpu} {done : Nat} (bound : done ≤ (key load s.cpu).count)
    (copied : Copied (setupMemory s.cpu 4).read now.mem.read
      (address s.cpu.regs.rdx 8) s.cpu.regs.rdi done) :
    HasImage load.actualEntry now.mem := by
  intro i hi
  rw [copied, if_neg, setupLoaded h 4 (by decide) i hi]
  intro written
  have dstInside := copyInside (key load s.cpu) h.geometry bound written
  have codeInside : (region (key load s.cpu).entry
      (imageSize os.profile + if os.profile = .linuxRV then 2 else 0)).Contains
        (address load.actualEntry i) := by
    apply insideOf h.geometry.codeValid
    cases os <;> simpa [image, imageSize, OS.profile] using hi
  exact h.geometry.separatedImage _ dstInside codeInside

private theorem stackAtPrefix {os : OS} {load : Load os.profile} {s : State} (h : Entry load s)
    {now : Cpu} {done : Nat} (bound : done ≤ (key load s.cpu).count)
    (copied : Copied (setupMemory s.cpu 4).read now.mem.read
      (address s.cpu.regs.rdx 8) s.cpu.regs.rdi done) :
    now.mem.readSize .q s.cpu.regs.rsp = continuation load := by
  rw [← h.link]
  apply Mem.readN_congr
  intro i hi
  change now.mem.read (address s.cpu.regs.rsp i) = s.cpu.mem.read (address s.cpu.regs.rsp i)
  have inStack : (region (key load s.cpu).stack os.profile.stack).Contains
      (address s.cpu.regs.rsp i) := by
    apply insideOf h.geometry.stackValid
    cases os <;> exact hi
  have apart := fun written => h.geometry.separatedStack _ written inStack
  have notWritten : ¬ Inside (address s.cpu.regs.rdx 8) done (address s.cpu.regs.rsp i) :=
    fun written => apart (copyInside (key load s.cpu) h.geometry bound written)
  rw [copied, if_neg notWritten]
  exact initializedFrame h _ apart

def loopRegisters (s : Cpu) (done remaining : Nat) : Regs :=
  { s.regs with
    rax := 0
    rsi := address s.regs.rdi done
    rdi := address s.regs.rdx (8 + done)
    rcx := BitVec.ofNat 64 remaining }

theorem finishLoop {os : OS} {load : Load os.profile} {s : State} (h : Entry load s)
    {now : Cpu} (live : now.ms = none) (rip : now.rip = address load.actualEntry 30)
    (regs : now.regs = loopRegisters s.cpu (key load s.cpu).count 0)
    (same : ambient now = ambient s.cpu)
    (copied : Copied (setupMemory s.cpu 4).read now.mem.read
      (address s.cpu.regs.rdx 8) s.cpu.regs.rdi (key load s.cpu).count) :
    ∃ out : Cpu, Executes load.actualEntry (suffix (key load s.cpu)) now out ∧
      abi load s.cpu out ∧ ambient out = ambient s.cpu ∧
      Copied (setupMemory s.cpu 4).read out.mem.read
        (address s.cpu.regs.rdx 8) s.cpu.regs.rdi (key load s.cpu).count := by
  let leaveState := { now with rip := address load.actualEntry 32 }
  let out := { leaveState with
    rip := continuation load
    regs := { loopRegisters s.cpu (key load s.cpu).count 0 with rsp := address s.cpu.regs.rsp 8 } }
  have loaded := imageAtPrefix h (Nat.le_refl _) copied
  have stack := stackAtPrefix h (Nat.le_refl _) copied
  have zero : now.regs.rcx = 0 := by simp [regs, loopRegisters]
  have pass : step moveByte now = leaveState := by
    rw [emptyStep _ live zero]
    simp [leaveState, rip, addressOf]
  have canonicalLeave : canonical (leaveState.mem.readSize .q leaveState.regs.rsp) = true := by
    simpa [leaveState, regs, loopRegisters, stack] using h.continuationCanonical
  have returnExec : step leave leaveState = out := by
    rw [returnStep leaveState live canonicalLeave]
    simp [out, leaveState, regs, loopRegisters, stack, address]
  refine ⟨out, ?_, ?_, same, copied⟩
  · have leaveTrace : Executes load.actualEntry [observation leave leaveState] leaveState out := by
      apply Executes.next (i := leave) (s := leaveState) live
        (fetchAt _ _ 32 1 leave loaded rfl rfl (by decide) (by decide))
      rw [returnExec]
      exact .stop out
    have traced := Executes.next live (fetchAt _ _ 30 2 moveByte loaded rip rfl (by decide)
      (by decide)) (pass.symm ▸ leaveTrace)
    have observations : observation moveByte now :: [observation leave (step moveByte now)] =
        suffix (key load s.cpu) := by
      rw [pass]
      simp [suffix, observation, moveByte, leave, rip, leaveState, regs, loopRegisters, key]
    rw [observations] at traced
    exact traced
  · exact ⟨rfl, live, rfl⟩

private theorem listTransfer (p : Public) (start left : Nat) :
    transfers p start (left + 1) = transfer p start :: transfers p (start + 1) left := by
  unfold transfers
  rw [List.range_succ_eq_map]
  simp [Function.comp_def, Nat.add_assoc, Nat.add_comm 1]

theorem repeatLoop {os : OS} {load : Load os.profile} {s : State} (h : Entry load s)
    (done remaining : Nat) (total : done + remaining = (key load s.cpu).count) (now : Cpu)
    (live : now.ms = none) (rip : now.rip = address load.actualEntry 30)
    (regs : now.regs = loopRegisters s.cpu done remaining)
    (same : ambient now = ambient s.cpu)
    (copied : Copied (setupMemory s.cpu 4).read now.mem.read
      (address s.cpu.regs.rdx 8) s.cpu.regs.rdi done) :
    ∃ out : Cpu, Executes load.actualEntry
      (transfers (key load s.cpu) done remaining ++ suffix (key load s.cpu)) now out ∧
      abi load s.cpu out ∧ ambient out = ambient s.cpu ∧
      Copied (setupMemory s.cpu 4).read out.mem.read
        (address s.cpu.regs.rdx 8) s.cpu.regs.rdi (key load s.cpu).count := by
  induction remaining generalizing done now with
  | zero =>
    have eq : done = (key load s.cpu).count := by omega
    subst done
    simpa [transfers] using finishLoop h live rip regs same copied
  | succ left ih =>
    have fits : (key load s.cpu).count < 2^64 := countFits h.geometry.countBound
    have nz : now.regs.rcx ≠ 0 := by
      intro isZero
      have unsigned := congrArg BitVec.toNat isZero
      simp [regs, loopRegisters, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show left + 1 < 2^64 by omega)] at unsigned
    have df : now.flags.df = false := by
      exact (congrArg (fun a => a.1.df) same).trans h.direction
    let next := step moveByte now
    have nextStep := repeatStep now live df nz
    have nextRegs : next.regs = loopRegisters s.cpu (done+1) left := by
      simp [next, nextStep, regs, loopRegisters, address, BitVec.ofNat_add, BitVec.add_assoc]
      bv_omega
    have nextCopied : Copied (setupMemory s.cpu 4).read next.mem.read
        (address s.cpu.regs.rdx 8) s.cpu.regs.rdi (done+1) := by
      have safe : Quic.Copy.ForwardSafe (address s.cpu.regs.rdx 8) s.cpu.regs.rdi
          (key load s.cpu).count := Or.inr (fun a written => h.geometry.separatedSource _
            (copyInside (key load s.cpu) h.geometry (Nat.le_refl _) written))
      refine Quic.Copy.extend (copyDestinationFit (key load s.cpu) h.geometry) h.geometry.srcValid
        safe copied (by omega) ?_ ?_
      · intro j hj
        have eq : j = 0 := by omega
        subst j
        simp [next, nextStep, regs, loopRegisters, addressOf, Mem.read_write_same]
      · intro a apart
        simp only [next, nextStep, regs, loopRegisters]
        exact Mem.read_write_ne _ _ _ _ (by simpa [addressOf] using apart 0 (by decide))
    have liveNext : next.ms = none := by simp [next, nextStep, live]
    have pcNext : next.rip = address load.actualEntry 30 := by simp [next, nextStep, rip]
    have sameNext : ambient next = ambient s.cpu := by simpa [next, nextStep, ambient] using same
    obtain ⟨out, tail, result⟩ := ih (done+1) (by omega) next liveNext pcNext nextRegs sameNext nextCopied
    refine ⟨out, ?_, result⟩
    have stepTrace := Executes.next live
      (fetchAt _ _ 30 2 moveByte (imageAtPrefix h (by omega) copied) rip rfl
        (by decide) (by decide)) tail
    rw [listTransfer]
    have nzNat : BitVec.ofNat 64 (left+1) ≠ 0#64 := by
      simpa only [regs, loopRegisters] using nz
    simpa [observation, moveByte, nzNat, rip, regs, loopRegisters, transfer, key] using stepTrace

end Quic.CidPut.X86_64
