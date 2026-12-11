import Expected.QuicCopyX86_64
import Proofs.QuicCopyReference
import X86.Theorems
import Std.Tactic.BVDecide

namespace Quic.Copy.X86_64
open X86

set_option maxHeartbeats 1500000

theorem address_add (base : Address) (i j : Nat) :
    address (address base i) j = address base (i + j) := by
  simp only [address, BitVec.ofNat_add, BitVec.add_assoc]

private theorem fetchAt (entry : Address) (s : Cpu) (off width : Nat) (i : Instr)
    (loaded : HasImage entry s.mem) (pc : s.rip = address entry off)
    (widthIs : widthAt off = width)
    (bound : off + width ≤ image.length) (decoded : decode ((image.drop off).take width) = some i) :
    fetch entry s = some i := by
  have mapped : (List.range width).map (fun j => UInt8.ofBitVec (s.mem.read (address s.rip j))) =
      (image.drop off).take width := by
    have length : width ≤ image.length - off := by omega
    apply List.ext_getElem
    · simp [Nat.min_eq_left length]
    · intro j h hj
      have jw : j < width := by simpa using h
      have inside : off+j < image.length := by omega
      simp [pc, address_add, loaded _ inside, List.getElem!_eq_getElem?_getD,
        List.getElem?_eq_getElem inside]
  unfold fetch
  have offset : (s.rip - entry).toNat = off := by
    rw [pc]
    have cancel : address entry off - entry = BitVec.ofNat 64 off := by unfold address; bv_omega
    have limit : off < 2^64 := by simp [image] at bound; omega
    rw [cancel, BitVec.toNat_ofNat, Nat.mod_eq_of_lt limit]
  rw [offset, widthIs]
  dsimp only
  rw [mapped]
  exact decoded

private theorem loadStep (s : Cpu) (live : s.ms = none) :
    step loadCount s = { s with
      rip := address s.rip 3
      regs := { s.regs with rcx := s.mem.readSize .q s.regs.rdx } } := by
  simp [loadCount, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Regs.get, Regs.set, Ea.addr, Ea.offset, Value.writeView, address]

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

private theorem statusStep (s : Cpu) (live : s.ms = none) :
    step setStatus s = { s with rip := address s.rip 5, regs := {s.regs with rax := 0} } := by
  simp [setStatus, step, Cpu.stopped, live, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Regs.set,
    Value.writeView, Value.trunc, Size.mask, address]

private theorem returnStep (s : Cpu) (live : s.ms = none)
    (canonicalTarget : canonical (s.mem.readSize .q s.regs.rsp) = true) :
    step leave s = {s with rip := s.mem.readSize .q s.regs.rsp, regs := {s.regs with rsp := s.regs.rsp + 8}} := by
  simp [leave, step, Cpu.stopped, Cpu.setReg, Cpu.readMem,
    Regs.get, Regs.set, canonicalTarget, Value.writeView, live]

private theorem imageAtPrefix {entry : Address} {before now : Cpu} (conditions : Entry entry before)
    {done : Nat} (bound : done ≤ conditions.count)
    (copied : Copied before.mem.read now.mem.read before.regs.rdi before.regs.rsi done) :
    HasImage entry now.mem := by
  intro i hi
  rw [copied, if_neg, conditions.loaded i hi]
  intro written
  exact conditions.disjointCode _ ⟨written.1, by have := written.2; omega⟩ i hi rfl

private theorem stackAtPrefix {entry : Address} {before now : Cpu} (conditions : Entry entry before)
    {done : Nat} (bound : done ≤ conditions.count)
    (copied : Copied before.mem.read now.mem.read before.regs.rdi before.regs.rsi done) :
    now.mem.readSize .q before.regs.rsp = before.mem.readSize .q before.regs.rsp := by
  apply Mem.readN_congr
  intro i hi
  change now.mem.read (address before.regs.rsp i) = _
  rw [copied, if_neg]
  · rfl
  intro written
  exact conditions.disjointStack _ ⟨written.1, by have := written.2; omega⟩ i hi rfl

private def suffixTrace (entry stack : Address) : List Event :=
  [⟨⟨address entry 3, 2⟩, none, none⟩, ⟨⟨address entry 5, 5⟩, none, none⟩,
   ⟨⟨address entry 10, 1⟩, some ⟨stack, 8⟩, none⟩]

private def loopRegisters (s : Cpu) (done remaining : Nat) : Regs :=
  { s.regs with
    rsi := address s.regs.rsi done
    rdi := address s.regs.rdi done
    rcx := BitVec.ofNat 64 remaining }

private def returnedRegisters (s : Cpu) (n : Nat) : Regs :=
  { loopRegisters s n 0 with
    rax := 0
    rsp := s.regs.rsp + 8 }

private theorem listTransfer (entry dst src : Address) (i n : Nat) :
    transfers entry dst src i (n+1) =
      transfer entry dst src i :: transfers entry dst src (i+1) n := by
  simp [transfers, List.range_succ_eq_map, List.map_map, Function.comp_def,
    Nat.succ_eq_add_one, Nat.add_comm]
  intro i _
  congr 1
  omega

private theorem finishLoop {entry : Address} {before now : Cpu} (conditions : Entry entry before)
    (live : now.ms = none) (rip : now.rip = address entry 3)
    (regs : now.regs = loopRegisters before conditions.count 0)
    (same : ambient now = ambient before)
    (copied : Copied before.mem.read now.mem.read before.regs.rdi before.regs.rsi conditions.count) :
    ∃ out : Cpu, Executes entry (suffixTrace entry before.regs.rsp) now out ∧
      out.rip = before.mem.readSize .q before.regs.rsp ∧ out.ms = none ∧
      out.regs = returnedRegisters before conditions.count ∧ ambient out = ambient before ∧
      Copied before.mem.read out.mem.read before.regs.rdi before.regs.rsi conditions.count := by
  let status := { now with rip := address entry 5 }
  let leaveState := { status with
    rip := address entry 10
    regs := {status.regs with rax := 0} }
  let out := { leaveState with
    rip := before.mem.readSize .q before.regs.rsp
    regs := returnedRegisters before conditions.count }
  have loaded := imageAtPrefix conditions (Nat.le_refl _) copied
  have stack := stackAtPrefix conditions (Nat.le_refl _) copied
  have zero : now.regs.rcx = 0 := by simp [regs, loopRegisters]
  have pass : step moveByte now = status := by
    rw [emptyStep _ live zero]
    simp [status, rip, address_add]
  have success : step setStatus status = leaveState := by
    rw [statusStep status (show status.ms = none from live)]
    simp [leaveState, status, address_add]
  have stackReg : leaveState.regs.rsp = before.regs.rsp := by
    simp [leaveState, status, regs, loopRegisters]
  have continuation : leaveState.mem.readSize .q leaveState.regs.rsp =
      before.mem.readSize .q before.regs.rsp := by
    rw [stackReg]
    exact stack
  have returnExec : step leave leaveState = out := by
    have canonicalLeave : canonical (leaveState.mem.readSize .q leaveState.regs.rsp) = true := by
      rw [continuation]
      exact conditions.continuationCanonical
    rw [returnStep leaveState live canonicalLeave]
    rw [continuation]
    simp [out, leaveState, status, regs, returnedRegisters, loopRegisters]
  refine ⟨out, ?_, rfl, live, rfl, same, copied⟩
  have returnTrace : Executes entry [observation leave leaveState] leaveState out := by
    apply Executes.next (i := leave) (s := leaveState) live
      (fetchAt entry leaveState 10 1 leave loaded rfl rfl (by decide) (by decide))
    rw [returnExec]
    exact .stop out
  have statusTrace : Executes entry (observation setStatus status :: [observation leave leaveState]) status out := by
    apply Executes.next (i := setStatus) (s := status) live
      (fetchAt entry status 5 5 setStatus loaded rfl rfl (by decide) (by decide))
    rwa [success]
  have suffix : Executes entry (observation moveByte now :: observation setStatus status ::
      [observation leave leaveState]) now out := by
    apply Executes.next (i := moveByte) live
      (fetchAt entry now 3 2 moveByte loaded rip rfl (by decide) (by decide))
    rwa [pass]
  simpa [suffixTrace, observation, moveByte, setStatus, leave, zero, rip, status, leaveState, stackReg,
    regs, loopRegisters] using suffix

private theorem repeatLoop {entry : Address} {before : Cpu} (conditions : Entry entry before)
    (done remaining : Nat) (total : done + remaining = conditions.count) (now : Cpu)
    (live : now.ms = none) (rip : now.rip = address entry 3)
    (regs : now.regs = loopRegisters before done remaining)
    (same : ambient now = ambient before)
    (copied : Copied before.mem.read now.mem.read before.regs.rdi before.regs.rsi done) :
    ∃ out : Cpu,
      Executes entry (transfers entry before.regs.rdi before.regs.rsi done remaining ++
        suffixTrace entry before.regs.rsp) now out ∧
      out.rip = before.mem.readSize .q before.regs.rsp ∧ out.ms = none ∧
      out.regs = returnedRegisters before conditions.count ∧ ambient out = ambient before ∧
      Copied before.mem.read out.mem.read before.regs.rdi before.regs.rsi conditions.count := by
  induction remaining generalizing done now with
  | zero =>
    have eq : done = conditions.count := by omega
    subst done
    simpa [transfers] using finishLoop conditions live rip regs same copied
  | succ left ih =>
    have countFits := conditions.countFits
    have nz : now.regs.rcx ≠ 0 := by
      intro isZero
      have unsigned := congrArg BitVec.toNat isZero
      simp [regs, loopRegisters, BitVec.toNat_ofNat,
        Nat.mod_eq_of_lt (show left + 1 < 2^64 by omega)] at unsigned
    have df : now.flags.df = false := by
      have flag := congrArg (fun a => a.1.df) same
      exact flag.trans conditions.df
    let next := step moveByte now
    have nextStep := repeatStep now live df nz
    have nextRegs : next.regs = loopRegisters before (done+1) left := by
      simp [next, nextStep, regs, loopRegisters, address, BitVec.ofNat_add, BitVec.add_assoc]
      bv_omega
    have nextCopied : Copied before.mem.read next.mem.read before.regs.rdi before.regs.rsi (done+1) := by
      apply extend conditions.destinationFits conditions.sourceFits (.inr conditions.separated) copied (by omega)
      · intro j hj
        have eq : j = 0 := by omega
        subst j
        simp [next, nextStep, regs, loopRegisters]
      · intro p apart
        simp only [next, nextStep, regs, loopRegisters]
        exact Mem.read_write_ne _ _ _ _ (by simpa using apart 0 (by decide))
    have liveNext : next.ms = none := by simp [next, nextStep, live]
    have pcNext : next.rip = address entry 3 := by simp [next, nextStep, rip]
    have sameNext : ambient next = ambient before := by simpa [next, nextStep, ambient] using same
    obtain ⟨out, tail, result⟩ := ih (done+1) (by omega) next liveNext pcNext nextRegs sameNext nextCopied
    refine ⟨out, ?_, result⟩
    have stepTrace := Executes.next live
      (fetchAt entry now 3 2 moveByte (imageAtPrefix conditions (by omega) copied) rip rfl
        (by decide) (by decide)) tail
    rw [listTransfer]
    have nzNat : BitVec.ofNat 64 (left+1) ≠ 0#64 := by
      simpa only [regs, loopRegisters] using nz
    simpa [observation, moveByte, nzNat, rip, regs, loopRegisters, transfer] using stepTrace

theorem call : CallExpected := by
  intro entry before conditions
  let start := step loadCount before
  have loaded := loadStep before conditions.running
  have live : start.ms = none := by simp [start, loaded, conditions.running]
  have pc : start.rip = address entry 3 := by simp [start, loaded, conditions.rip]
  have regs : start.regs = loopRegisters before 0 conditions.count := by
    simp [start, loaded, conditions.readableCount, loopRegisters, address]
  have same : ambient start = ambient before := by simp [start, loaded, ambient]
  have initial : Copied before.mem.read start.mem.read before.regs.rdi before.regs.rsi 0 := by
    simpa [start, loaded] using copied_zero before.mem.read before.regs.rdi before.regs.rsi
  obtain ⟨out, tail, returnPC, liveOut, regsOut, ambientOut, bytesOut⟩ :=
    repeatLoop conditions 0 conditions.count (by omega) start live pc regs same initial
  refine ⟨out, ?_, returnPC, liveOut, ?_, ambientOut, bytesOut⟩
  · have first := Executes.next conditions.running
      (fetchAt entry before 0 3 loadCount conditions.loaded (by simp [conditions.rip, address])
        rfl (by decide) (by decide)) tail
    simpa [expectedTrace, suffixTrace, observation, loadCount, Ea.addr, Ea.offset, Regs.get,
      conditions.rip] using first
  · simpa [returnedRegisters, loopRegisters] using regsOut

theorem determinate : DeterminateExpected := by
  intro entry s t u a b left
  induction left generalizing u b with
  | stop =>
    intro right same
    cases right with
    | stop => exact ⟨rfl, rfl⟩
    | next => cases same
  | next live loaded rest ih =>
    intro right same
    cases right with
    | stop => cases same
    | next _ loaded' rest' =>
      rw [loaded] at loaded'
      cases loaded'
      obtain ⟨trace, result⟩ := ih _ _ rest' (by simpa using same)
      exact ⟨congrArg _ trace, result⟩

end Quic.Copy.X86_64
