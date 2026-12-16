import Expected.QuicConnCloseRISCV64Whole
import Proofs.QuicConnCloseRISCV64
import Proofs.QuicCloseTimerRISCV64Equal

noncomputable section

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000
set_option linter.unusedSimpArgs false
namespace Quic.ConnClose.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.PTOPeriodUncapped (smoothOffset varianceOffset delayOffset)
open Quic.PTOPeriodUncapped.RISCV64 (relativeAddress)
open Quic.CloseTimer.RISCV64 (Placement view maintained owns wordMem slot Frame mappedCongr)

private theorem frontFrame (f : FrontFrame p c s) : stateFrame p c s :=
  ⟨fun r kept => f.1 r (by
      rcases kept with ⟨pc, npc, _, _, r5, r6, r10, _⟩
      simp [clobbered, pc, npc, r5, r6, r10]),
    (fun i a _ => f.2 i a), f.retains⟩

private theorem composeFrame (f : FrontFrame p c s)
    (t : Frame p (timerAt c s) u) : stateFrame p c u :=
  ⟨fun r kept => (t.1 r kept).trans ((frontFrame f).1 r kept),
    (fun i front tail => (t.2 i tail).trans (f.2 i front)), f.retains.trans t.retains⟩

private theorem timerEntry (e : Entry p c) (plat : TimerBoundary p c)
    (front : FrontFrame p c s) (pc : s.regs.get? .PC = some c.timer.base)
    (conn : s.regs.get? .x10 = some c.timer.conn) :
    Quic.CloseTimer.RISCV64.Entry p (timerAt c s) := by
  let orig := plat.placed
  exact {
    pc := pc
    conn := conn
    clock := (front.1 .x11 (by simp [clobbered])).trans e.clock
    stack := (front.1 .x2 (by simp [clobbered])).trans e.stack
    link := (front.1 .x1 (by simp [clobbered])).trans e.link
    stackAlign := orig.stackAlign
    stackLow := orig.stackLow
    returnAlign := e.returnAlign
    codeAlign := orig.codeAlign
    codeExtent := orig.codeExtent
    ptoLow := orig.ptoLow
    connExtent := e.connExtent
    clockExtent := e.clockExtent
    contiguous := orig.contiguous
    separateWords := orig.separateWords
    keptSeparate := orig.keptSeparate
    connStack := orig.connStack
    connClock := orig.connClock
    clockStack := orig.clockStack
    ptoConn := orig.ptoConn
    ptoStack := orig.ptoStack
    platform := plat.boundary s front }

private theorem preserveReads (e : Entry p c) (front : FrontFrame p c s)
    (loc : Word) (locKept : loc ∈ Quic.CloseTimer.RISCV64.keptInputs c.timer) :
    mappedBytes (view p s) loc 8 = mappedBytes (view p c.timer.initial) loc 8 := by
  apply mappedCongr
  intro i hi
  have same := front.2 (p.physical (relativeAddress loc i)).toNat (fun b hb =>
    e.timerSeparate loc (List.mem_cons_of_mem _ (List.mem_append_left _ locKept)) i hi b hb)
  exact congrArg (·.getD 0) same

theorem stableTiming (e : Entry p c) (front : FrontFrame p c s) :
    Quic.CloseTimer.RISCV64.ptoInputs p (timerAt c s) = Quic.CloseTimer.RISCV64.ptoInputs p c.timer ∧
    Quic.CloseTimer.RISCV64.snapshot p (timerAt c s) = Quic.CloseTimer.RISCV64.snapshot p c.timer := by
  have sm := preserveReads e front (c.timer.conn + smoothOffset) (by simp [Quic.CloseTimer.RISCV64.keptInputs])
  have vr := preserveReads e front (c.timer.conn + varianceOffset) (by simp [Quic.CloseTimer.RISCV64.keptInputs])
  have dl := preserveReads e front (c.timer.conn + delayOffset) (by simp [Quic.CloseTimer.RISCV64.keptInputs])
  exact ⟨by simp [Quic.CloseTimer.RISCV64.ptoInputs, timerAt, sm, vr, dl],
    preserveReads e front c.timer.clock (by simp [Quic.CloseTimer.RISCV64.keptInputs])⟩

private theorem foldMem (p : Placement) (xs : List (Word × Word)) (s t : RAMMachine) (h : s.mem = t.mem) :
    (xs.foldl (fun m (a, v) => patchWord m (p.physical a) v) s).mem =
      (xs.foldl (fun m (a, v) => patchWord m (p.physical a) v) t).mem := by
  induction xs generalizing s t with
  | nil => exact h
  | cons a tail ih => exact ih _ _ (wordMem s t _ _ h)

private theorem composeMemory (e : Entry p c) (front : FrontFrame p c s)
    (old : ¬ 3 ≤ (lifecycle p c).toNat) (mem : s.mem = (prefixMemory p c).mem) :
    (Quic.CloseTimer.RISCV64.expectedMemory p (timerAt c s)).mem = (expectedMemory p c).mem := by
  have timing := stableTiming e front
  let data := Quic.CloseTimer.RISCV64.ptoInputs p c.timer
  let deadline := (Quic.CloseTimer.reference (Quic.CloseTimer.RISCV64.snapshot p c.timer)
    data.smooth data.variance data.delay).2.closeAt
  let writes := [(c.timer.conn + Quic.CloseTimer.RISCV64.closeOffset, deadline),
    (c.timer.conn + Quic.CloseTimer.RISCV64.lossOffset, (-1 : Word)),
    (c.timer.conn + Quic.CloseTimer.RISCV64.pingOffset, (-1 : Word))]
  let count : List (Word × Word) := [(c.timer.conn + Quic.PTOPeriodUncapped.countOffset, 0)]
  let f : RAMMachine → Word × Word → RAMMachine := fun m (a, v) => patchWord m (p.physical a) v
  let stores := (outcome (fun a => mappedBytes (view p c.timer.initial) a 8)
    c.timer.conn c.timer.clock c.error c.reason).2
  let before := if priorReason p c = 0 then 4 else 3
  have shape : stores = prefixStores p c ++ count ++ writes := by
    change (connectionWrites c.timer.conn
      (reference (lifecycle p c) (flags p c) (priorReason p c)
        (mappedBytes (view p c.timer.initial) c.error 8) (mappedBytes (view p c.timer.initial) c.reason 8)
        (Quic.CloseTimer.RISCV64.snapshot p c.timer) data.smooth data.variance data.delay).2) = _
    unfold reference
    rw [if_neg old]
    unfold prefixStores
    by_cases zero : priorReason p c = 0
    · simp only [if_pos zero]
      rfl
    · simp only [if_neg zero]
      rfl
  have len : (prefixStores p c).length = before := by
    unfold prefixStores before
    by_cases zero : priorReason p c = 0
    · simp only [if_pos zero]
      rfl
    · simp only [if_neg zero]
      rfl
  have first : stores.take before = prefixStores p c := by
    rw [shape, ← len, List.append_assoc, List.take_left]
  have last : (stores.drop before).take 1 = count ∧ (stores.drop before).drop 1 = writes := by
    rw [shape, ← len, List.append_assoc, List.drop_left]
    exact ⟨rfl, rfl⟩
  let updates := scratch c ++ count ++ scratchResult p c ++ writes
  have destination : expectedMemory p c = updates.foldl f (prefixMemory p c) := by
    change (if 3 ≤ (lifecycle p c).toNat then c.timer.initial
      else (stores.take before ++ scratch c ++ (stores.drop before).take 1 ++ scratchResult p c ++
        (stores.drop before).drop 1).foldl f c.timer.initial) = _
    rw [if_neg old, first, last.1, last.2]
    simp only [updates, List.foldl_append, prefixMemory, f]
  have prep : Quic.CloseTimer.RISCV64.prefixMemory p (timerAt c s) =
      (scratch c ++ count).foldl f s := by
    simp only [Quic.CloseTimer.RISCV64.prefixMemory, timerAt, scratch, count, f, List.cons_append,
      List.nil_append, List.foldl_cons, List.foldl_nil]
    rfl
  have finish (m : RAMMachine) :
      Quic.CloseTimer.RISCV64.finishMemory p (timerAt c s) m deadline = writes.foldl f m := by
    simp only [Quic.CloseTimer.RISCV64.finishMemory, timerAt, writes, f, List.foldl_cons, List.foldl_nil]
  have source : Quic.CloseTimer.RISCV64.expectedMemory p (timerAt c s) = updates.foldl f s := by
    unfold Quic.CloseTimer.RISCV64.expectedMemory
    rw [timing.1, timing.2]
    change Quic.CloseTimer.RISCV64.finishMemory p (timerAt c s)
      (Quic.CloseTimer.RISCV64.throughCallMemory p (timerAt c s)) deadline = _
    rw [finish]
    unfold Quic.CloseTimer.RISCV64.throughCallMemory Quic.CloseTimer.RISCV64.postPeriod
    rw [timing.1, prep]
    simp only [updates, scratchResult, List.foldl_append]
    have slotEq : slot (timerAt c s) 4 = slot c.timer 4 := rfl
    cases (Quic.PTOPeriodUncapped.result (Quic.CloseTimer.RISCV64.ptoInputs p c.timer)).2 <;>
      simp only [Option.toList, List.map_nil, List.map_cons, List.foldl_nil, List.foldl_cons, f, slotEq]

  rw [source, destination]
  exact foldMem p updates s _ mem

theorem equal : WholeExpected := by
  intro p c e plat
  obtain ⟨middle, ran, frame, out⟩ := prefix_equal p c e
  by_cases old : 3 ≤ (lifecycle p c).toNat
  · rw [if_pos old] at out
    refine ⟨middle, middle, [], ran, frame, by simp [old], ⟨frontFrame frame, out.1, ?_, ?_, out.2.1⟩, ?_, ?_⟩
    · exact (frame.1 .x1 (by simp [clobbered])).trans e.link
    · exact (frame.1 .x2 (by simp [clobbered])).trans e.stack
    · simpa [expectedMemory, old] using out.2.2
    · simp [frontTrace, old]
  · rw [if_neg old] at out
    obtain ⟨pc, conn, mem⟩ := out
    have entry := timerEntry e plat frame pc conn
    obtain ⟨lease⟩ := plat.leaf middle frame
    let call := timerAt c middle
    obtain ⟨ctx, resumed, trace, front, nested, pto, ra, inputs, assembled, frontSteps,
      retPC, retSP, retStatus, retMem, retFrame, argConn, argSpace, argOut, ⟨output⟩⟩ :=
      Quic.CloseTimer.RISCV64.through_call_ready p call entry lease
    obtain ⟨t, tail, saved, atCaller, lr, sp, status, result, tailSteps⟩ :=
      Quic.CloseTimer.RISCV64.suffix_equal p call resumed entry retFrame retPC retSP retStatus retMem
    have args : Quic.CloseTimer.RISCV64.LeafArgs (timerState p call) ctx :=
      ⟨inputs, pto, argConn, argSpace, argOut, ra⟩
    let events := Quic.CloseTimer.RISCV64.scheduleTrace (timerState p call) ctx
    have arithmetic := Quic.CloseTimer.arithmetic_equal (Quic.CloseTimer.RISCV64.snapshot p call)
      (Quic.CloseTimer.RISCV64.ptoInputs p call).smooth (Quic.CloseTimer.RISCV64.ptoInputs p call).variance
      (Quic.CloseTimer.RISCV64.ptoInputs p call).delay
    have resultEq : t.mem = (Quic.CloseTimer.RISCV64.expectedMemory p call).mem :=
      result.trans (congrArg (fun date =>
        (Quic.CloseTimer.RISCV64.finishMemory p call (Quic.CloseTimer.RISCV64.throughCallMemory p call) date).mem) arithmetic)
    refine ⟨middle, t, events, ran, frame, ?_, ⟨composeFrame frame saved, atCaller, lr, sp, status⟩,
      resultEq.trans (composeMemory e frame old mem), ?_⟩
    · rw [if_neg old]
      exact ⟨entry, mem, ctx, output, resumed, args, front, retPC, nested, tail, rfl⟩
    · have frontBound : (frontTrace p c).length ≤ 15 := by
        by_cases h : priorReason p c = 0#64 <;> simp [frontTrace, old, h]
      simp only [events, Quic.CloseTimer.RISCV64.scheduleTrace, timerState, List.length_map, ← assembled, List.length_append]
      omega

end Quic.ConnClose.RISCV64
