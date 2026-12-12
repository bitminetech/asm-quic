import Proofs.QuicAppPendingRISCV64Slot

noncomputable section
namespace Quic.AppPending.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

set_option maxRecDepth 1000000
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

variable {allow : ReadPolicy}

def slotAddress (table index : Address) : Address := table + index * 352

/-- The chain admits every mapped load used by an occupied slot. The witness
follows the stored successor words through the terminal sentinel. -/
inductive ReadableSlots (allow : ReadPolicy) (mapping : LinuxMapping) (footprint : Nat → Prop) (entry : RAMMachine)
    (conn table : Address) : Address → List Address → Prop where
  | end : ReadableSlots allow mapping footprint entry conn table (-1) []
  | next {index : Address} {tail : List Address}
      (valid : index ≠ -1)
      (nextGrant : ∀ m, BodyFrame footprint entry m →
        ReadGrant allow mapping m (slotAddress table index + 24) 8)
      (idGrant : ∀ m, BodyFrame footprint entry m →
        ReadGrant allow mapping m (slotAddress table index + 32) 8)
      (reads : SlotReads allow mapping footprint entry conn (slotAddress table index))
      (rest : ReadableSlots allow mapping footprint entry conn table
        (mappedBytes mapping (slotAddress table index + 24) 8) tail) :
      ReadableSlots allow mapping footprint entry conn table index (index :: tail)

def slotPending (mapping : LinuxMapping) (conn slot mode : Address) : Bool :=
  mappedBytes mapping (slot + 32) 8 != -1 && liveSlotDecision mapping conn slot mode

def scanPending (mapping : LinuxMapping) (conn table mode : Address) (slots : List Address) : Bool :=
  slots.any (fun i => slotPending mapping conn (slotAddress table i) mode)

private theorem scan_preserve {s t : RAMMachine} (regs : ScanRegs s t)
    {table conn mode : Address} (atTable : s.regs.get? .x10 = some table)
    (atConn : s.regs.get? .x11 = some conn) (atMode : s.regs.get? .x12 = some mode)
    (atSentinel : s.regs.get? .x14 = some (-1)) (atStride : s.regs.get? .x15 = some 352) :
    t.regs.get? .x10 = some table ∧ t.regs.get? .x11 = some conn ∧ t.regs.get? .x12 = some mode ∧
      t.regs.get? .x14 = some (-1) ∧ t.regs.get? .x15 = some 352 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  all_goals
    first
    | exact (regs _ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans atTable
    | exact (regs _ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans atConn
    | exact (regs _ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans atMode
    | exact (regs _ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans atSentinel
    | exact (regs _ (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans atStride

/-- Execute every visited slot and either stop at the first eligible stream
or reach the sentinel. The upper bound covers every finite slot witness. -/
theorem fetched_scan {mapping : LinuxMapping} {footprint : Nat → Prop} {base conn table mode : Address}
    {entry : RAMMachine} (platform : PrefixPlatform allow mapping footprint base entry)
    {index : Address} {slots : List Address}
    (chain : ReadableSlots allow mapping footprint entry conn table index slots)
    (s : RAMMachine) (frame : BodyFrame footprint entry s)
    (pc : s.regs.get? .PC = some (address base 78))
    (atIndex : s.regs.get? .x5 = some index) (atTable : s.regs.get? .x10 = some table)
    (atConn : s.regs.get? .x11 = some conn) (atMode : s.regs.get? .x12 = some mode)
    (atSentinel : s.regs.get? .x14 = some (-1)) (atStride : s.regs.get? .x15 = some 352) :
    let ready := scanPending mapping conn table mode slots
    ∃ n t, ExactSteps allow base n s t ∧ n ≤ 32 * slots.length + 1 ∧ BodyFrame footprint entry t ∧
      t.regs.get? .PC = some (address base (exitStart ready)) ∧ t.mem = s.mem ∧ ScanRegs s t := by
  induction chain generalizing s with
  | «end» =>
    obtain ⟨t, ran, same, dst, mem, regs⟩ := scan_end platform frame pc atIndex atSentinel
    exact ⟨1, t, ran, by decide, same, dst, mem, regs⟩
  | @next index tail valid nextGrant idGrant reads rest ih =>
    obtain ⟨q, head, qFrame, qPC, qIndex, qSlot, qMem, qRegs⟩ :=
      scan_head platform frame pc atIndex valid atTable atSentinel atStride nextGrant idGrant
    have ⟨qTable, qConn, qMode, qSentinel, qStride⟩ :=
      scan_preserve qRegs atTable atConn atMode atSentinel atStride
    let slot := slotAddress table index
    let id := mappedBytes mapping (slot + 32) 8
    change q.regs.get? .PC = some (address base (if id = -1 then 78 else 100)) at qPC
    by_cases absent : id = -1
    · rw [if_pos absent] at qPC
      obtain ⟨n, t, restRun, bound, stable, finalPC, mem, regs⟩ :=
        ih q qFrame qPC qIndex qTable qConn qMode qSentinel qStride
      have rejected : (id != (-1 : Address)) = false := bne_eq_false_iff_eq.mpr absent
      have same : scanPending mapping conn table mode (index :: tail) =
          scanPending mapping conn table mode tail := by
        change ((id != -1 && _) || _) = _
        simp only [rejected, Bool.false_and, Bool.false_or] <;> rfl
      exact ⟨6 + n, t, head.append restRun, by simp only [List.length_cons]; omega,
        stable, by simpa only [same] using finalPC, mem.trans qMem, qRegs.trans regs⟩
    · rw [if_neg absent] at qPC
      obtain ⟨n, u, bound, slotRun⟩ := slot_decision platform qFrame qPC qSlot qConn qMode reads
      let live := liveSlotDecision mapping conn slot mode
      have accepted : (id != (-1 : Address)) = true := bne_iff_ne.mpr absent
      have decision : scanPending mapping conn table mode (index :: tail) =
          (live || scanPending mapping conn table mode tail) := by
        change ((id != -1 && live) || _) = _
        simp only [accepted, Bool.true_and] <;> rfl
      have uRegs := qRegs.trans slotRun.regs.scan
      have uMem := slotRun.memory.trans qMem
      cases picked : live
      · have atLoop : u.regs.get? .PC = some (address base 78) := by
          have whereAt : u.regs.get? .PC = some (address base (slotExit live)) := slotRun.pc
          simpa only [picked, slotExit, Bool.false_eq_true, if_false] using whereAt
        have ⟨uTable, uConn, uMode, uSentinel, uStride⟩ :=
          scan_preserve uRegs atTable atConn atMode atSentinel atStride
        obtain ⟨m, t, restRun, tailBound, stable, finalPC, mem, regs⟩ :=
          ih u slotRun.frame atLoop (slotRun.regs.next.trans qIndex) uTable uConn uMode uSentinel uStride
        exact ⟨6 + n + m, t, (head.append slotRun.executed).append restRun,
          by simp only [List.length_cons]; omega, stable,
          by simpa only [decision, picked, Bool.false_or] using finalPC,
          mem.trans uMem, uRegs.trans regs⟩
      · have atExit : u.regs.get? .PC = some (address base 252) := by
          have whereAt : u.regs.get? .PC = some (address base (slotExit live)) := slotRun.pc
          simpa only [picked, slotExit, if_true] using whereAt
        exact ⟨6 + n, u, head.append slotRun.executed, by simp only [List.length_cons]; omega, slotRun.frame,
          by simpa only [decision, picked, Bool.true_or] using atExit, uMem, uRegs⟩

def connectionAddress (mapping : LinuxMapping) (state offset : Address) : Address :=
  state + mappedBytes mapping offset 8

def tableAddress (mapping : LinuxMapping) (state : Address) : Address :=
  state + mappedBytes mapping (state + 928) 8

def firstSlot (mapping : LinuxMapping) (conn : Address) : Address :=
  mappedBytes mapping (conn + 2184) 8

def establishment (mapping : LinuxMapping) (conn : Address) : Bool :=
  (mappedBytes mapping (conn + 8) 8 == 2) &&
    (mappedBytes mapping (conn + 1336) 8 &&& 6 == 2)

def controlPending (mapping : LinuxMapping) (conn : Address) : Bool :=
  mappedBytes mapping (conn + 72) 8 &&& 0x61c0 != 0 ||
    mappedBytes mapping (conn + 224) 8 != -1

def nativePending (mapping : LinuxMapping) (state offset mode : Address) (slots : List Address) : Bool :=
  let conn := connectionAddress mapping state offset
  let table := tableAddress mapping state
  let selector := mappedBytes mapping mode 8
  (selector == 0 || establishment mapping conn) &&
    (controlPending mapping conn || scanPending mapping conn table selector slots)

structure InvocationReads (allow : ReadPolicy) (mapping : LinuxMapping) (footprint : Nat → Prop) (s : RAMMachine)
    (state offset mode : Address) : Prop where
  readOffset : ∀ m, BodyFrame footprint s m → ReadGrant allow mapping m offset 8
  readMode : ∀ m, BodyFrame footprint s m → ReadGrant allow mapping m mode 8
  stateWord : ∀ m, BodyFrame footprint s m → ReadGrant allow mapping m (connectionAddress mapping state offset + 8) 8
  keyFlags : ∀ m, BodyFrame footprint s m → ReadGrant allow mapping m (connectionAddress mapping state offset + 1336) 8
  connFlags : ∀ m, BodyFrame footprint s m → ReadGrant allow mapping m (connectionAddress mapping state offset + 72) 8
  retire : ∀ m, BodyFrame footprint s m → ReadGrant allow mapping m (connectionAddress mapping state offset + 224) 8
  table : ∀ m, BodyFrame footprint s m → ReadGrant allow mapping m (state + 928) 8
  first : ∀ m, BodyFrame footprint s m → ReadGrant allow mapping m (connectionAddress mapping state offset + 2184) 8

private theorem fetched_control_scan {mapping : LinuxMapping} {footprint : Nat → Prop}
    {base state offset mode output : Address} {entry s : RAMMachine} (slots : List Address)
    (platform : PrefixPlatform allow mapping footprint base entry)
    (reads : InvocationReads allow mapping footprint entry state offset mode)
    (chain : ReadableSlots allow mapping footprint entry (connectionAddress mapping state offset)
      (tableAddress mapping state) (firstSlot mapping (connectionAddress mapping state offset)) slots)
    (frame : BodyFrame footprint entry s) (pc : s.regs.get? .PC = some (address base 32))
    (atState : s.regs.get? .x10 = some state)
    (atConn : s.regs.get? .x11 = some (connectionAddress mapping state offset))
    (atMode : s.regs.get? .x12 = some (mappedBytes mapping mode 8))
    (atOutput : s.regs.get? .x13 = some output) :
    let ready := controlPending mapping (connectionAddress mapping state offset) ||
      scanPending mapping (connectionAddress mapping state offset) (tableAddress mapping state)
        (mappedBytes mapping mode 8) slots
    ∃ n t, ExactSteps allow base n s t ∧ n ≤ 32 * slots.length + 14 ∧ BodyFrame footprint entry t ∧
      t.regs.get? .PC = some (address base (exitStart ready)) ∧ t.mem = s.mem ∧
      t.regs.get? .x13 = some output := by
  intro ready
  let conn := connectionAddress mapping state offset
  let ctrl := controlPending mapping conn
  obtain ⟨prepareCount, q, prepareRun, prepareBound, qFrame, qPC, qMem, qSentinel, qRegs⟩ :=
    control_gate platform frame pc atConn reads.connFlags reads.retire
  have decision : ctrl = true ↔ (mappedBytes mapping (conn + 72) 8 &&& 0x61c0 ≠ 0 ∨
      mappedBytes mapping (conn + 224) 8 ≠ -1) := by
    simp [ctrl, controlPending]
  have preserveOut : q.regs.get? .x13 = some output :=
    (qRegs .x13 (by decide) (by decide) (by decide) (by decide) (by decide)).trans atOutput
  cases ctrlValue : ctrl
  · have noControl : ¬(mappedBytes mapping (conn + 72) 8 &&& 0x61c0 ≠ 0 ∨
        mappedBytes mapping (conn + 224) 8 ≠ -1) := by
      intro h
      have yes := decision.mpr h
      simp only [ctrlValue, Bool.false_eq_true] at yes
    change q.regs.get? .PC = some (address base (if mappedBytes mapping (conn + 72) 8 &&& 0x61c0 ≠ 0 ∨
      mappedBytes mapping (conn + 224) 8 ≠ -1 then 252 else 60)) at qPC
    rw [if_neg noControl] at qPC
    have qConn : q.regs.get? .x11 = some conn :=
      (qRegs .x11 (by decide) (by decide) (by decide) (by decide) (by decide)).trans atConn
    have qState : q.regs.get? .x10 = some state :=
      (qRegs .x10 (by decide) (by decide) (by decide) (by decide) (by decide)).trans atState
    have qMode : q.regs.get? .x12 = some (mappedBytes mapping mode 8) :=
      (qRegs .x12 (by decide) (by decide) (by decide) (by decide) (by decide)).trans atMode
    obtain ⟨u, setupRun, uFrame, uPC, uMem, uTable, uFirst, uStride, uRegs⟩ :=
      setup_scan platform qFrame qPC qConn qState reads.table reads.first
    have uConn : u.regs.get? .x11 = some conn :=
      (uRegs .x11 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans qConn
    have uMode : u.regs.get? .x12 = some (mappedBytes mapping mode 8) :=
      (uRegs .x12 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans qMode
    have uSentinel : u.regs.get? .x14 = some (-1) :=
      (uRegs .x14 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans
        (qSentinel noControl)
    have uOutput : u.regs.get? .x13 = some output :=
      (uRegs .x13 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans preserveOut
    obtain ⟨n, t, scan, bound, stable, dst, mem, regs⟩ :=
      fetched_scan (conn := conn) (table := tableAddress mapping state) (mode := mappedBytes mapping mode 8)
        platform chain u uFrame uPC uFirst uTable uConn uMode uSentinel uStride
    refine ⟨prepareCount + 5 + n, t, (prepareRun.append setupRun).append scan, by omega,
      stable, ?_, (mem.trans uMem).trans qMem, ?_⟩
    · change t.regs.get? .PC = some
        (address base (exitStart (ctrl || scanPending mapping conn (tableAddress mapping state)
          (mappedBytes mapping mode 8) slots)))
      simpa only [ctrlValue, Bool.false_or] using dst
    · exact (regs .x13 (by decide) (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide) (by decide)).trans uOutput
  · have work := decision.mp ctrlValue
    change q.regs.get? .PC = some (address base (if mappedBytes mapping (conn + 72) 8 &&& 0x61c0 ≠ 0 ∨
      mappedBytes mapping (conn + 224) 8 ≠ -1 then 252 else 60)) at qPC
    rw [if_pos work] at qPC
    refine ⟨prepareCount, q, prepareRun, by omega, qFrame, ?_, qMem, preserveOut⟩
    change q.regs.get? .PC = some
      (address base (exitStart (ctrl || scanPending mapping conn (tableAddress mapping state)
        (mappedBytes mapping mode 8) slots)))
    simpa only [ctrlValue, Bool.true_or] using qPC

/-- Follow the selected mode through all gates and any available stream-list
suffix. The prefix leaves RAM untouched and retains the output address. -/
theorem fetched_until_exit {mapping : LinuxMapping} {footprint : Nat → Prop}
    {base state offset mode output : Address} (s : RAMMachine) (slots : List Address)
    (platform : PrefixPlatform allow mapping footprint base s)
    (reads : InvocationReads allow mapping footprint s state offset mode)
    (chain : ReadableSlots allow mapping footprint s (connectionAddress mapping state offset)
      (tableAddress mapping state) (firstSlot mapping (connectionAddress mapping state offset)) slots)
    (pc : s.regs.get? .PC = some (address base 0))
    (atState : s.regs.get? .x10 = some state) (atOffset : s.regs.get? .x11 = some offset)
    (atMode : s.regs.get? .x12 = some mode) (atOutput : s.regs.get? .x13 = some output) :
    ∃ n t, ExactSteps allow base n s t ∧ n ≤ 32 * slots.length + 25 ∧ BodyFrame footprint s t ∧
      t.regs.get? .PC = some (address base (exitStart (nativePending mapping state offset mode slots))) ∧
      t.mem = s.mem ∧ t.regs.get? .x13 = some output := by
  let conn := connectionAddress mapping state offset
  let selector := mappedBytes mapping mode 8
  obtain ⟨q, args, qMem, qFrame, qPC, qConn, qMode, qRegs⟩ :=
    enter_arguments s pc atState atOffset atMode (fun m off frame site => platform.fetch m frame off site)
      reads.readOffset reads.readMode
  have qState : q.regs.get? .x10 = some state :=
    (qRegs .x10 (by decide) (by decide) (by decide) (by decide)).trans atState
  have qOutput : q.regs.get? .x13 = some output :=
    (qRegs .x13 (by decide) (by decide) (by decide) (by decide)).trans atOutput
  have qStaged : BodyFrame footprint s (staged base q 6) :=
    bodyFrame_trans qFrame (bodyFrame_put _ _ _ _ (by simp [ScratchRegister]))
  obtain ⟨u, modeRun, uPC, uMem, uRegs⟩ := select_mode (allow := allow) qPC qMode
    (platform.fetch q qFrame 6 (by decide)) (platform.fetch _ qStaged 6 (by decide))
    (platform.fetch q qFrame 32 (by decide)).aligned
  have selected := args.append modeRun
  have uFrame : BodyFrame footprint s u := by
    apply bodyFrame_trans qFrame
    refine ⟨?_, ?_⟩
    · intro reg held _
      refine (uRegs reg ?_ ?_).symm
      · intro same
        subst reg
        exact held (by simp [ScratchRegister])
      · intro same
        subst reg
        exact held (by simp [ScratchRegister])
    · intro index _
      rw [uMem]
  have uState : u.regs.get? .x10 = some state :=
    (uRegs .x10 (by decide) (by decide)).trans qState
  have uConn : u.regs.get? .x11 = some conn :=
    (uRegs .x11 (by decide) (by decide)).trans qConn
  have uMode : u.regs.get? .x12 = some selector :=
    (uRegs .x12 (by decide) (by decide)).trans qMode
  have uOutput : u.regs.get? .x13 = some output :=
    (uRegs .x13 (by decide) (by decide)).trans qOutput
  change u.regs.get? .PC = some (address base (if selector = 0 then 32 else 8)) at uPC
  let controlOrStreams := controlPending mapping conn ||
    scanPending mapping conn (tableAddress mapping state) selector slots
  have definition : nativePending mapping state offset mode slots =
      ((selector == 0 || establishment mapping conn) && controlOrStreams) := rfl
  by_cases piggyback : selector = 0
  · rw [if_pos piggyback] at uPC
    obtain ⟨n, t, body, bound, kept, dst, mem, out⟩ :=
      fetched_control_scan slots platform reads chain uFrame uPC uState uConn uMode uOutput
    have value : nativePending mapping state offset mode slots = controlOrStreams := by
      rw [definition, beq_iff_eq.mpr piggyback, Bool.true_or, Bool.true_and]
    exact ⟨4 + n, t, selected.append body, by omega, kept,
      by simpa only [value] using dst, (mem.trans uMem).trans qMem, out⟩
  · rw [if_neg piggyback] at uPC
    obtain ⟨g, v, guards, atMost, kept, atGate, mem, regs⟩ :=
      strict_gate platform uFrame uPC uConn reads.stateWord reads.keyFlags
    let eligible := mappedBytes mapping (conn + 8) 8 = 2 ∧
      mappedBytes mapping (conn + 1336) 8 &&& 6 = 2
    change v.regs.get? .PC = some (address base (if eligible then 32 else 262)) at atGate
    have test : establishment mapping conn = true ↔ eligible := by
      unfold establishment eligible
      simp only [Bool.and_eq_true, beq_iff_eq]
    have nonzero : (selector == 0) = false := beq_eq_false_iff_ne.mpr piggyback
    have vOut : v.regs.get? .x13 = some output :=
      (regs .x13 (by decide) (by decide) (by decide) (by decide)).trans uOutput
    by_cases ok : eligible
    · rw [if_pos ok] at atGate
      have vState : v.regs.get? .x10 = some state :=
        (regs .x10 (by decide) (by decide) (by decide) (by decide)).trans uState
      have vConn : v.regs.get? .x11 = some conn :=
        (regs .x11 (by decide) (by decide) (by decide) (by decide)).trans uConn
      have vMode : v.regs.get? .x12 = some selector :=
        (regs .x12 (by decide) (by decide) (by decide) (by decide)).trans uMode
      obtain ⟨n, t, body, bound, stable, dst, finalMem, out⟩ :=
        fetched_control_scan slots platform reads chain kept atGate vState vConn vMode vOut
      have value : nativePending mapping state offset mode slots = controlOrStreams := by
        rw [definition, nonzero, test.mpr ok, Bool.false_or, Bool.true_and]
      exact ⟨4 + g + n, t, (selected.append guards).append body, by omega,
        stable, by simpa only [value] using dst, ((finalMem.trans mem).trans uMem).trans qMem, out⟩
    · rw [if_neg ok] at atGate
      have closed : establishment mapping conn = false := by
        cases outcome : establishment mapping conn
        · rfl
        · exact (ok (test.mp outcome)).elim
      have value : nativePending mapping state offset mode slots = false := by
        rw [definition, nonzero, closed, Bool.false_or, Bool.false_and]
      exact ⟨4 + g, v, selected.append guards, by omega, kept,
        by simpa only [value] using atGate, (mem.trans uMem).trans qMem, vOut⟩

structure InvocationOutput (footprint : Nat → Prop) (entry : RAMMachine)
    (output physical : Address) : Prop where
  write : ∀ s, BodyFrame footprint entry s → OrdinaryWordWrite s output physical
  separate : ∀ i, i < 8 → ¬footprint (physical + BitVec.ofNat 64 i).toNat
  aligned : output.toNat % 8 = 0

private theorem exit_platform {mapping : LinuxMapping} {footprint : Nat → Prop}
    {base output physical : Address} {entry q : RAMMachine}
    (platform : PrefixPlatform allow mapping footprint base entry)
    (write : InvocationOutput footprint entry output physical)
    (toExit : BodyFrame footprint entry q) :
    ExitPlatform allow mapping footprint base q output physical where
  fetch s localFrame := platform.fetch s (bodyFrame_trans toExit (bodyFrame_of_kept localFrame))
  write s localFrame := write.write s (bodyFrame_trans toExit (bodyFrame_of_kept localFrame))
  outside := write.separate
  outputAligned := write.aligned

/-- The entire invocation retires linked Sail instructions, returns status
zero through the original link register, and writes one physical RAM word. -/
theorem fetched_invocation {mapping : LinuxMapping} {footprint : Nat → Prop}
    {base state offset mode output physical target : Address} (s : RAMMachine) (slots : List Address)
    (platform : PrefixPlatform allow mapping footprint base s)
    (reads : InvocationReads allow mapping footprint s state offset mode)
    (write : InvocationOutput footprint s output physical)
    (chain : ReadableSlots allow mapping footprint s (connectionAddress mapping state offset)
      (tableAddress mapping state) (firstSlot mapping (connectionAddress mapping state offset)) slots)
    (pc : s.regs.get? .PC = some (address base 0))
    (atState : s.regs.get? .x10 = some state) (atOffset : s.regs.get? .x11 = some offset)
    (atMode : s.regs.get? .x12 = some mode) (atOutput : s.regs.get? .x13 = some output)
    (atLink : s.regs.get? .x1 = some target) (linkAligned : Sail.BitVec.access target 0 = 0#1) :
    let pending := nativePending mapping state offset mode slots
    ∃ n t, ExactSteps allow base n s t ∧ n ≤ 32 * slots.length + 29 ∧ BodyFrame footprint s t ∧
      t.regs.get? .PC = some target ∧ t.regs.get? .x10 = some 0 ∧
      t.mem = (patchWord s physical (if pending then 1 else 0)).mem := by
  intro pending
  obtain ⟨n, q, checked, bound, frame, entry, mem, outputReg⟩ :=
    fetched_until_exit s slots platform reads chain pc atState atOffset atMode atOutput
  have qLink : q.regs.get? .x1 = some target := by
    rw [← frame.1 .x1 (by simp [ScratchRegister]) (by decide)]
    exact atLink
  obtain ⟨t, returned, kept, whereTo, status, patched⟩ :=
    fetched_exit (exit_platform platform write frame) pending (frame_refl _ _) entry outputReg qLink linkAligned
  have effect : (patchWord q physical (if pending then 1 else 0)).mem =
      (patchWord s physical (if pending then 1 else 0)).mem := by
    have sameState : (patchWord q physical (if pending then 1 else 0)).mem =
        (patchWord { q with mem := s.mem } physical (if pending then 1 else 0)).mem := by
      simp only [← mem]
    have sameMemory : (patchWord { q with mem := s.mem } physical (if pending then 1 else 0)).mem =
        (patchWord s physical (if pending then 1 else 0)).mem := rfl
    exact sameState.trans sameMemory
  have finishBound : (if pending then 4 else 3) ≤ 4 := by cases pending <;> decide
  exact ⟨n + (if pending then 4 else 3), t, checked.append returned, by omega,
    bodyFrame_trans frame (bodyFrame_of_kept kept), whereTo, status, patched.trans effect⟩

end Quic.AppPending.RISCV64

#print axioms Quic.AppPending.RISCV64.fetched_invocation
