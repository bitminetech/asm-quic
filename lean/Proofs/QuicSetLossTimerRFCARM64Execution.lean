import Expected.QuicSetLossTimerRFCARM64Execution
import Proofs.QuicSetLossTimerRFCARM64LossScan
import Proofs.QuicSetLossTimerRFCARM64LossGate
import Proofs.QuicSetLossTimerRFCARM64ProbeScan
import Proofs.QuicSetLossTimerRFCARM64Finish
import Proofs.QuicSetLossTimerRFCARM64Fetch
import Proofs.QuicSetLossTimerRFCARM64ProbeUpdate
import Proofs.QuicSetLossTimerRFCARM64AntiSetup
import Proofs.QuicSetLossTimerRFCARM64AntiGate
import Proofs.QuicSetLossTimerRFCARM64Amplification
import Proofs.QuicSetLossTimerRFCSelection

namespace Quic.SetLossTimer.RFC9002.ARM64

open Arm64
open Quic.SetLossTimer.ARM64 (Event)
open Quic.PTOPeriod (apart connectionSize smoothOffset varianceOffset delayOffset countOffset)
open Quic.PTOPeriod.ARM64 (addr ptr)
open Quic.CloseTimer.ARM64 (frameRead statePerm subApart apartSymm separateOffset
  write64_readOutside word_roundtrip)

set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

private theorem scratchJoin {sp : Word} {a b c : Memory}
    (first : ProbeScratch sp a b) (second : ProbeScratch sp b c) : ProbeScratch sp a c := by
  induction second with
  | same => exact first
  | index _ _ ih => exact .index ih _
  | result _ _ ih => exact .result ih _

private theorem connField {s : State} {base : Word} (e : TimerExecutionEntry base s) (off : Word)
    (fits : off.toNat + 8 ≤ connectionSize) :
    apart (ptr s 0 + off) 8 (frame s) 80 := by
  simpa only [BitVec.add_zero, BitVec.ofNat_toNat] using subApart e.connectionSeparate
    (i := off.toNat) (j := 0) (m := 8) (n := 80) fits (by decide)

private theorem packetField (space : Space) (off : Word)
    (kind : off = spaceFlightOffset ∨ off = spaceSentOffset) :
    (BitVec.ofNat 64 (Quic.Space.offset space.layout) + off).toNat + 8 ≤ connectionSize := by
  rcases kind with rfl | rfl <;> cases space <;> decide +kernel

private theorem packetMember (addr : Word) (space : Space) (off : Word)
    (kind : off = spaceFlightOffset ∨ off = spaceSentOffset) :
    Quic.SetLossTimer.spaceBase addr space + off ∈ connectionReadSlots addr := by
  rcases kind with rfl | rfl <;> cases space <;> simp [connectionReadSlots]

private theorem slotDisjoint (s : State) (i j : Nat) (a : i < 9) (b : j < 9) (h : i ≠ j) :
    apart (frame s + BitVec.ofNat 64 (8*i)) 8 (frame s + BitVec.ofNat 64 (8*j)) 8 := by
  rcases Nat.lt_or_gt_of_ne h with h | h
  · exact separateOffset (frame s) (i := 8*i) (m := 8) (j := 8*j) (n := 8) (by omega) (by omega)
  · exact apartSymm (separateOffset (frame s) (i := 8*j) (m := 8) (j := 8*i) (n := 8)
      (by omega) (by omega))

private theorem keptStack (s : State) (i : Nat) (valid : i < 9) (a : i ≠ 6) (b : i ≠ 7)
    {m : Memory} (scratch : ProbeScratch (frame s) (applyStackWords s (lossWrites s)) m) :
    m.read64 (frame s + BitVec.ofNat 64 (8*i)) =
      (applyStackWords s (lossWrites s)).read64 (frame s + BitVec.ofNat 64 (8*i)) :=
  scratchRead scratch (slotDisjoint s i 6 valid (by decide) a) (slotDisjoint s i 7 valid (by decide) b)

private theorem skipSlot (s : State) (i j : Nat) (valid : i < 9) (hj : j < 9)
    (ne : i ≠ j) (n : Memory) (v : Word) :
    (n.write64 (frame s + BitVec.ofNat 64 (8*j)) v).read64 (frame s + BitVec.ofNat 64 (8*i)) =
      n.read64 (frame s + BitVec.ofNat 64 (8*i)) :=
  write64_readOutside _ _ _ _ (slotDisjoint s i j valid hj ne)

private def writeSlot (s : State) (m : Memory) (value : Nat × Word) : Memory :=
  m.write64 (frame s + BitVec.ofNat 64 (8 * value.1)) value.2

private theorem skipSlots (s : State) (m : Memory) (i : Nat) (hi : i < 9)
    (writes : List (Nat × Word)) (outside : ∀ w ∈ writes, w.1 < 9 ∧ i ≠ w.1) :
    (writes.foldl (writeSlot s) m).read64 (frame s + BitVec.ofNat 64 (8*i)) =
      m.read64 (frame s + BitVec.ofNat 64 (8*i)) := by
  induction writes generalizing m with
  | nil => rfl
  | cons head tail ih =>
    obtain ⟨bound, ne⟩ := outside head (by simp)
    rw [List.foldl_cons, ih _ (fun w member => outside w (by simp [member]))]
    exact skipSlot s i head.1 hi bound ne _ _

private theorem lastSavedSlot (s : State) (i : Nat) (hi : i < 9) (value : Word)
    (before after : List (Nat × Word)) (outside : ∀ w ∈ after, w.1 < 9 ∧ i ≠ w.1) :
    ((before ++ (i, value) :: after).foldl (writeSlot s) s.mem).read64
      (frame s + BitVec.ofNat 64 (8*i)) = value := by
  rw [List.foldl_append, List.foldl_cons, skipSlots s _ i hi _ outside]
  exact word_roundtrip _ _ _

private theorem savedWords (s : State) (i : Fin 9) (saved : i.val < 6 ∨ i.val = 8)
    {m : Memory} (scratch : ProbeScratch (frame s) (applyStackWords s (lossWrites s)) m) :
    m.read64 (frame s + BitVec.ofNat 64 (8*i.val)) =
      [ptr s 29, ptr s 30, ptr s 19, ptr s 20, ptr s 21, ptr s 22, 0, 0, ptr s 1][i.val]! := by
  have i6 : i.val ≠ 6 := by omega
  have i7 : i.val ≠ 7 := by omega
  rw [keptStack s i i.isLt i6 i7 scratch]
  have slots : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 ∨ i.val = 3 ∨ i.val = 4 ∨ i.val = 5 ∨ i.val = 8 := by omega
  let p : List (Nat × Word) :=
    [(0, ptr s 29), (1, ptr s 30), (2, ptr s 19), (3, ptr s 20), (4, ptr s 21), (5, ptr s 22), (8, ptr s 1)]
  let q : List (Nat × Word) :=
    [(6, 0), (7, 344), (6, 1), (7, Quic.Space.Registered.result 1), (6, 2), (7, Quic.Space.Registered.result 2)]
  have physical : (p ++ q).map (fun (i,v) => (frame s + BitVec.ofNat 64 (8*i), v)) =
      lossWrites s := by
    simp [p, q, lossWrites, initialSpaceWords, prefixStores, stackWords]
  unfold applyStackWords
  rw [← physical, List.foldl_map]
  change ((p ++ q).foldl (writeSlot s) s.mem).read64 _ = _
  obtain ⟨n, hn⟩ := i
  dsimp at slots ⊢
  rcases slots with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact lastSavedSlot s 0 (by decide) _ [] (p.drop 1 ++ q) (by simp [p, q])
  · exact lastSavedSlot s 1 (by decide) _ (p.take 1) (p.drop 2 ++ q) (by simp [p, q])
  · exact lastSavedSlot s 2 (by decide) _ (p.take 2) (p.drop 3 ++ q) (by simp [p, q])
  · exact lastSavedSlot s 3 (by decide) _ (p.take 3) (p.drop 4 ++ q) (by simp [p, q])
  · exact lastSavedSlot s 4 (by decide) _ (p.take 4) (p.drop 5 ++ q) (by simp [p, q])
  · exact lastSavedSlot s 5 (by decide) _ (p.take 5) (p.drop 6 ++ q) (by simp [p, q])
  · exact lastSavedSlot s 8 (by decide) _ (p.take 6) q (by simp [q])

private theorem lossInside (s : State) : InsideFrame s (lossWrites s) :=
  addInside s _ 2 (addInside s _ 1 (firstInside s))

private theorem loadedTimer {s : State} {base : Word} {m : Memory}
    (e : TimerExecutionEntry base s) (h : ProbeScratch (frame s) (applyStackWords s (lossWrites s)) m) :
    HasImage base m :=
  scratchImage h (intactImage (lossInside s) e.image e.codeSeparation)
    (slotSeparate e.codeSeparation (j := 48) (by decide))
    (slotSeparate e.codeSeparation (j := 56) (by decide))

private theorem loadedSpace {s : State} {base : Word} {m : Memory}
    (e : TimerExecutionEntry base s) (h : ProbeScratch (frame s) (applyStackWords s (lossWrites s)) m) :
    Quic.Space.ARM64.HasImage (spaceBase base) m :=
  scratchImage h (intactImage (lossInside s) e.calleeImage e.calleeSeparate)
    (slotSeparate e.calleeSeparate (j := 48) (by decide))
    (slotSeparate e.calleeSeparate (j := 56) (by decide))

private theorem loadedPeriod {s : State} {base : Word} {m : Memory}
    (e : TimerExecutionEntry base s) (h : ProbeScratch (frame s) (applyStackWords s (lossWrites s)) m) :
    Quic.PTOPeriodUncapped.ARM64.HasImage (ptoBase base) m :=
  scratchImage h (intactImage (lossInside s) e.periodImage e.periodSeparate)
    (slotSeparate e.periodSeparate (j := 48) (by decide))
    (slotSeparate e.periodSeparate (j := 56) (by decide))

private theorem intactRead {s : State} {m : Memory} (addr : Word)
    (h : ProbeScratch (frame s) (applyStackWords s (lossWrites s)) m)
    (apart : apart addr 8 (frame s) 80) : m.read64 addr = s.mem.read64 addr :=
  (scratchRead h (slotSeparate apart (j := 48) (by decide))
    (slotSeparate apart (j := 56) (by decide))).trans
    (originalRead (lossWrites s) addr (lossInside s) apart)

private theorem intactCanRead {s : State} {m : Memory} (addr : Word)
    (h : ProbeScratch (frame s) (applyStackWords s (lossWrites s)) m) (ok : s.mem.canRead addr 8 = true) :
    m.canRead addr 8 = true :=
  scratchCanRead h (frameRead _ _ _ _ ok)

private theorem intactCanWrite {s : State} {m : Memory} (addr : Word)
    (h : ProbeScratch (frame s) (applyStackWords s (lossWrites s)) m) (ok : s.mem.canWrite addr 8 = true) :
    m.canWrite addr 8 = true := by
  apply scratchCanWrite h
  unfold applyStackWords
  rwa [statePerm]

private theorem readConnection {base : Word} {s : State} {m : Memory}
    (entry : TimerExecutionEntry base s)
    (h : ProbeScratch (frame s) (applyStackWords s (lossWrites s)) m) (off : Word)
    (fits : off.toNat + 8 ≤ connectionSize) :
    m.read64 (ptr s 0 + off) = s.mem.read64 (ptr s 0 + off) :=
  intactRead _ h (connField entry off fits)

private theorem finalPart (base : Word) (s u : State) (e : TimerExecutionEntry base s)
    (h : ProbeScratch (frame s) (applyStackWords s (lossWrites s)) u.mem)
    (pc : u.pc = addr base 107) (running : u.status = .Running)
    (stack : u.sp = frame s) (conn : ptr u 19 = ptr s 0) :
    ∃ t, Retired (program base) u (finishTrace base u) t ∧
      t.mem = u.mem.write64 (ptr s 0+lossTimerOffset) (ptr u 21) ∧
      t.pc = ptr s 30 ∧ t.sp = s.sp ∧ t.status = .Running ∧ ptr t 0 = 0 ∧
      ptr t 19 = ptr s 19 ∧ ptr t 20 = ptr s 20 ∧ ptr t 21 = ptr s 21 ∧
      ptr t 22 = ptr s 22 ∧ ptr t 29 = ptr s 29 ∧ ptr t 30 = ptr s 30 := by
  have timerAddr : timerWordAddress u = ptr s 0 + lossTimerOffset := by
    unfold timerWordAddress
    rw [conn]
  have finish : FinishEntry base u := by
    refine ⟨loadedTimer e h, pc, running, ?_, ?_, ?_, ?_, ?_⟩
    · rw [stack]; exact frameAligned s e.stackAlignment
    · rw [timerAddr]; exact intactCanWrite _ h e.timerWritable
    · rw [timerAddr]; exact e.timerCodeSeparate
    · rw [timerAddr, stack]; exact apartSymm (connField e lossTimerOffset (by decide))
    · intro i; rw [stack]
      exact intactCanRead _ h (e.frameReadable ⟨i, by have := i.isLt; omega⟩)
  obtain ⟨t, fetched, mem, returnPC, live, sp, status, x29, x30, x19, x20, x21, x22, _, _⟩ :=
    finish_equal base u finish
  rw [timerAddr] at mem
  have restored : t.sp = s.sp := by rw [sp, stack, frame]; bv_omega
  have saved (i : Fin 9) (ok : i.val < 6 ∨ i.val = 8) :=
    savedWords s i ok h
  rw [stack] at returnPC x19 x20 x21 x22 x29 x30
  exact ⟨t, fetched, mem, returnPC.trans (saved 1 (by decide)), restored, live, status,
    x19.trans (saved 2 (by decide)), x20.trans (saved 3 (by decide)), x21.trans (saved 4 (by decide)),
    x22.trans (saved 5 (by decide)), x29.trans (by simpa using saved 0 (by decide)), x30.trans (saved 1 (by decide))⟩

theorem finish_execution_equal : FinishExecutionExpected := by
  intro base s u entry scratch pc status stack conn
  exact finalPart base s u entry scratch pc status stack conn

private theorem probeEntryAt (base : Word) (s u : State) (e : TimerExecutionEntry base s)
    (scratch : ProbeScratch (frame s) (applyStackWords s (lossWrites s)) u.mem)
    (pc : u.pc = addr base 41) (running : u.status = .Running)
    (stack : u.sp = frame s) (conn : ptr u 19 = ptr s 0)
    (index : ptr u 20 = 0) (empty : ptr u 21 = unset) :
    ProbeScanEntry base u := by
  have read (p : Word) (h : s.mem.canRead p 8 = true) : u.mem.canRead p 8 = true :=
    intactCanRead p scratch h
  have write (p : Word) (h : s.mem.canWrite p 8 = true) : u.mem.canWrite p 8 = true :=
    intactCanWrite p scratch h
  have i : Quic.Space.Registered.validIndex (ptr u 20) := by
    unfold Quic.Space.Registered.validIndex
    rw [index]
    decide
  have fields (space : Space) (offset : Word) (off : offset = spaceFlightOffset ∨ offset = spaceSentOffset) :
      u.mem.canRead (Quic.SetLossTimer.spaceBase (ptr u 19) space + offset) 8 = true := by
    rw [conn]
    exact read _ (e.connReadable _ (packetMember _ space offset off))
  have initial : probeSpace u = Quic.SetLossTimer.spaceBase (ptr u 19) .initial := by
    unfold probeSpace Quic.SetLossTimer.spaceBase
    rw [index]
    rfl
  refine ⟨⟨⟨loadedTimer e scratch, loadedSpace e scratch, pc, running, i, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    loadedPeriod e scratch, conn ▸ e.connExtent, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    index, empty, (fun space => fields space _ (Or.inl rfl)),
    (fun space => fields space _ (Or.inr rfl))⟩
  · rw [stack]; exact frameAligned s e.stackAlignment
  · rw [stack]; exact read _ e.slotRead
  · rw [stack]; exact write _ (e.frameWritable 6)
  · rw [stack]; exact write _ (e.frameWritable 7)
  · rw [stack]; exact slotSeparate e.codeSeparation (j := 48) (by decide)
  · rw [stack]; exact slotSeparate e.calleeSeparate (j := 48) (by decide)
  · rw [stack]; exact slotSeparate e.calleeSeparate (j := 56) (by decide)
  · rw [stack]; exact e.inputExtent
  · rw [stack]; exact e.outputExtent
  · rw [conn, stack]; exact e.connectionSeparate
  · rw [stack]; exact slotSeparate e.codeSeparation (j := 56) (by decide)
  · rw [stack]; exact slotSeparate e.periodSeparate (j := 48) (by decide)
  · rw [stack]; exact slotSeparate e.periodSeparate (j := 56) (by decide)
  · rw [stack]; exact read _ e.slotOutputRead
  · rw [initial]; exact fields .initial _ (Or.inl rfl)
  · rw [conn]; exact read _ (e.connReadable _ (by simp [connectionReadSlots, flagsOffset]))
  · rw [initial]; exact fields .initial _ (Or.inr rfl)
  · intro off h
    rw [conn]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      exact read _ (e.connReadable _ (by simp [connectionReadSlots]))

theorem reset_scan_equal : ResetScanExpected := by
  intro base s image running pc
  let t := (s.writeReg64 (.gpr 20) 0).setPC (addr base 41)
  refine ⟨t, ?_, rfl, running, rfl, rfl, rfl, ?_⟩
  · refine fetchedAt ⟨40, by decide⟩ image running pc
      (i := .moveWide .W64 .MOVZ (.gpr 20) 0 0) (by decide +kernel) ?_ (t := t) ?_ (.done _)
    · change (s.pc, [], []) = _
      rw [pc]
    · simp [Program.evalInst, execInstWithSvc, t, State.advancePC, State.setPC,
        State.writeReg64, State.writeReg, pc, addr, BitVec.add_assoc]
  · intro reg different
    simp [t, ptr, State.setPC, State.writeReg64, State.readReg64, RegFile.read, RegFile.write, different]

theorem anti_call_execution_equal : AntiCallExecutionExpected := by
  intro base s u entry scratch pc running stack conn arg0 arg1
  let r := recovery s.mem.read64 (ptr s 0) (ptr s 1)
  let input : Quic.PTOPeriodUncapped.PublicWords := ⟨0, r.smooth, r.variance, r.delay, r.backoff⟩
  have read (p : Word) (h : s.mem.canRead p 8 = true) : u.mem.canRead p 8 = true :=
    intactCanRead p scratch h
  have write (p : Word) (h : s.mem.canWrite p 8 = true) : u.mem.canWrite p 8 = true :=
    intactCanWrite p scratch h
  have clock : originAddress .antiDeadlock u = ptr s 1 := by
    change u.mem.read64 (u.sp + 64) = _
    rw [stack]
    exact savedWords s 8 (by decide) scratch
  have readInput (off : Word) (h : ptr s 0 + off ∈ connectionReadSlots (ptr s 0)) :
      u.mem.canRead (ptr u 0 + off) 8 = true := by
    rw [arg0]
    exact read _ (entry.connReadable _ h)
  have call : ProbeCallEntry .antiDeadlock base u := by
    refine ⟨⟨loadedTimer entry scratch, loadedPeriod entry scratch, pc, running, ?_, ?_,
      arg0 ▸ entry.connExtent, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      readInput _ (by simp [connectionReadSlots]), readInput _ (by simp [connectionReadSlots]),
      readInput _ (by simp [connectionReadSlots]), readInput _ (by simp [connectionReadSlots])⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [stack]; exact frameAligned s entry.stackAlignment
    · exact ((loadedTimer entry scratch) ⟨95, by decide⟩).1
    · rw [stack]; exact entry.inputExtent
    · rw [stack]; exact entry.outputExtent
    · rw [arg0, stack]; exact slotSeparate entry.connectionSeparate (j := 48) (by decide)
    · rw [arg0, stack]; exact slotSeparate entry.connectionSeparate (j := 56) (by decide)
    · exact separateOffset u.sp (i := 48) (m := 8) (j := 56) (n := 8) (by decide) (by decide)
    · rw [stack]; exact slotSeparate entry.codeSeparation (j := 48) (by decide)
    · rw [stack]; exact slotSeparate entry.periodSeparate (j := 48) (by decide)
    · rw [stack]; exact slotSeparate entry.periodSeparate (j := 56) (by decide)
    · rw [stack]; exact write _ (entry.frameWritable 6)
    · rw [stack]; exact write _ (entry.frameWritable 7)
    · rw [stack]; exact read _ entry.slotRead
    · rw [stack]; exact slotSeparate entry.codeSeparation (j := 56) (by decide)
    · rw [stack]; exact read _ entry.slotOutputRead
    · intro _; rw [stack]; exact read _ (entry.frameReadable 8)
    · rw [clock]; exact read _ entry.readClock
    · rw [clock, stack]; exact slotSeparate entry.clockSeparate (j := 48) (by decide)
    · rw [clock, stack]; exact slotSeparate entry.clockSeparate (j := 56) (by decide)
  obtain ⟨start, ret, due, launch, args, leaf, after, duePC, alive, dueStack, mem,
    deadlineWord, kept, _, ptoConn, ptoInput, ptoOutput, retStack, retStatus, retClock⟩ :=
    probe_access_equal .antiDeadlock base u call
  have periodWords : periodInputs u = input := by
    unfold periodInputs input
    rw [arg0, arg1]
    rw [readConnection entry scratch smoothOffset (by decide),
      readConnection entry scratch varianceOffset (by decide),
      readConnection entry scratch delayOffset (by decide),
      readConnection entry scratch countOffset (by decide)]
    rfl
  have clockValue : u.mem.read64 (originAddress .antiDeadlock u) = r.now := by
    rw [clock]
    exact intactRead _ scratch entry.clockSeparate
  have periodValue : probePeriod u = (Quic.PTOPeriodUncapped.result input).2.getD unset := by
    rw [probePeriod, periodWords]
  have changes : ProbeScratch (frame s) (applyStackWords s (lossWrites s)) due.mem := by
    rw [mem, periodCallMemory, stack]
    split
    · exact .index scratch _
    · exact .result (.index scratch _) _
  have code : HasImage base due.mem := loadedTimer entry changes
  let t := (due.writeReg64 (.gpr 21) (ptr due 9)).setPC (addr base 107)
  have upd := anti_deadlock_update_equal base due code alive duePC
  have run := LinkedFetched.timer launch (LinkedFetched.period leaf
    (LinkedFetched.timer after (LinkedFetched.timer upd (.done t))))
  have callEvents : periodCallTrace .antiDeadlock base u = publicPeriodCall .antiDeadlock base (frame s) := by
    simp only [periodCallTrace, publicPeriodCall, stack]
  have periodEvents : periodReturnTrace .antiDeadlock base ret =
      publicPeriodReturn .antiDeadlock base (frame s) (Quic.PTOPeriodUncapped.result input).1 := by
    simp only [periodReturnTrace, publicPeriodReturn, retStack, retStatus, stack, periodWords]
  have originEvents : originTrace .antiDeadlock base ret =
      publicOrigin .antiDeadlock base (frame s) (ptr s 1) := by
    simp only [originTrace, publicOrigin, retStack, retClock, stack, clock]
  have leafEvents : Quic.PTOPeriodUncapped.ARM64.fullTrace (ptoBase base) start =
      publicFullTrace (ptoBase base) (ptr s 0) (frame s + 48) (frame s + 56) input := by
    rw [public_period_trace, ptoConn, ptoInput, ptoOutput, stack, arg0, args, periodWords]
  refine ⟨t, ?_, rfl, alive, dueStack.trans stack, ?_, ?_, changes⟩
  · simpa only [callEvents, leafEvents, periodEvents, originEvents, clockValue, periodValue,
      publicProbeCompute, List.append_assoc, List.append_nil] using run
  · exact (kept 19 (by decide) (by decide)).trans conn
  · change ptr due 9 = _
    rw [deadlineWord, clockValue, periodValue]
    have eq := deadline_period_uncapped r .initial r.now
    exact eq.symm

private theorem liftTimer {base : Word} {s t : State} {events : List Event}
    (run : Retired (program base) s events t) : LinkedFetched base s events t := by
  simpa only [List.append_nil] using LinkedFetched.timer run (.done t)

private theorem antiPart (base : Word) (s f : State) (entry : TimerExecutionEntry base s)
    (scratch : ProbeScratch (frame s) (applyStackWords s (lossWrites s)) f.mem)
    (pc : f.pc = addr base 79) (alive : f.status = .Running) (stack : f.sp = frame s)
    (conn : ptr f 19 = ptr s 0)
    (packet : ptr f 22 = Quic.SetLossTimer.spaceBase (ptr s 0) .application)
    (unsetCandidate : ptr f 21 = unset) :
    let i := inputsAt s.mem.read64 (ptr s 0) (ptr s 1)
    ∃ u, LinkedFetched base f (publicAntiPart base (frame s) (ptr s 0) (ptr s 1) i) u ∧
      u.pc = addr base 107 ∧ u.status = .Running ∧ u.sp = frame s ∧ ptr u 19 = ptr s 0 ∧
      ptr u 21 = (if (i.recovery.space .application).inFlight = 0 ∧ ¬peerCompletedValidation i
        then probeDeadline i.recovery .initial i.recovery.now else unset) ∧
      ProbeScratch (frame s) (applyStackWords s (lossWrites s)) u.mem := by
  let i := inputsAt s.mem.read64 (ptr s 0) (ptr s 1)
  let r := i.recovery
  have hi : i = inputsAt s.mem.read64 (ptr s 0) (ptr s 1) := rfl
  have hr : r = i.recovery := rfl
  have app : appFlightAddress f = Quic.SetLossTimer.spaceBase (ptr s 0) .application + spaceFlightOffset := by
    simp only [appFlightAddress, packet]
  have role : serverAddress f = ptr s 0 + roleOffset := by
    simp only [serverAddress, roleOffset, conn]
  have flags : peerFlagsAddress f = ptr s 0 + flagsOffset := by
    simp only [peerFlagsAddress, flagsOffset, conn]
  have ack : ackAddress f = Quic.SetLossTimer.spaceBase (ptr s 0) .handshake + handshakeAckOffset := by
    simp only [ackAddress, conn]
  have read (p : Word) (h : p ∈ readSlots (ptr s 0)) : f.mem.canRead p 8 = true :=
    intactCanRead p scratch (entry.additionalReadable p h)
  obtain ⟨g, gate, gPC, gAlive, gMem, gSP, gKeep⟩ :=
    antiGate base f (loadedTimer entry scratch) alive pc
      (by rw [app]; exact read _ (List.mem_append_left _ (packetMember _ _ _ (Or.inl rfl))))
      (by intro _; rw [role]; exact read _ (by simp [readSlots, connectionReadSlots]))
      (by intro _ _; rw [flags]; exact read _ (by simp [readSlots, connectionReadSlots]))
      (by intro _ _; rw [ack]; exact read _ (by simp [readSlots]))
  have flight : f.mem.read64 (appFlightAddress f) = (r.space .application).inFlight := by
    rw [app]
    change f.mem.read64 (ptr s 0 + _ + spaceFlightOffset) = s.mem.read64 (ptr s 0 + _ + spaceFlightOffset)
    rw [BitVec.add_assoc]
    exact readConnection entry scratch _ (packetField .application _ (Or.inl rfl))
  have ackValue : f.mem.read64 (ackAddress f) = i.largestHandshakeAck := by
    rw [ack]
    change f.mem.read64 (ptr s 0 + _ + handshakeAckOffset) = s.mem.read64 (ptr s 0 + _ + handshakeAckOffset)
    rw [BitVec.add_assoc]
    exact readConnection entry scratch _ (by decide)
  have roleValue : f.mem.read64 (serverAddress f) = r.role := by
    rw [role]
    exact readConnection entry scratch _ (by decide)
  have flagsValue : f.mem.read64 (peerFlagsAddress f) = r.flags := by
    rw [flags]
    exact readConnection entry scratch _ (by decide)
  have peer : peerUnconfirmed f ↔ r.role = 0 ∧ r.confirmed = false := by
    unfold peerUnconfirmed
    rw [roleValue, flagsValue, flagsConfirmed]
    rfl
  have gateEvents : antiGateTrace base f = publicAntiGate base (ptr s 0) i := by
    have peerEvents : peerGateTrace base f = publicPeerGate base (ptr s 0) i := by
      unfold peerGateTrace peerPrefix publicPeerGate
      have roleWord := roleValue
      rw [role] at roleWord
      simp only [← hr, roleWord, role, flags, ack, peer, List.append_assoc]
      rfl
    unfold antiGateTrace publicAntiGate
    have flightWord := flight
    rw [app] at flightWord
    simp only [← hr, flightWord, app, peerEvents]
  have elig : antiEligible f ↔
      (r.space .application).inFlight = 0 ∧ ¬peerCompletedValidation i := by
    unfold antiEligible peerUnconfirmed peerCompletedValidation
    rw [flight, role, flags, ackValue, readConnection entry scratch roleOffset (by decide),
      readConnection entry scratch flagsOffset (by decide), flagsConfirmed]
    change ((r.space .application).inFlight = 0 ∧ (r.role = 0 ∧ r.confirmed = false) ∧
      i.largestHandshakeAck = unset) ↔
      (r.space .application).inFlight = 0 ∧
        ¬(r.role ≠ 0 ∨ i.largestHandshakeAck ≠ unset ∨ r.confirmed = true)
    simp only [not_or, Decidable.not_not, Bool.not_eq_true, and_assoc]
    exact and_congr_right (fun _ => and_congr_right (fun _ => and_comm))

  have gConn := (gKeep 19 (by decide)).trans conn
  have gSP := gSP.trans stack
  have gScratch : ProbeScratch (frame s) (applyStackWords s (lossWrites s)) g.mem := gMem ▸ scratch
  by_cases enable : (r.space .application).inFlight = 0 ∧ ¬peerCompletedValidation i
  · rw [if_pos (elig.mpr enable)] at gPC
    obtain ⟨h, prep, hPC, hAlive, hMem, hSP, hArg0, hArg1, hKeep⟩ :=
      antiSetup base g (loadedTimer entry gScratch) gAlive gPC
    have hScratch : ProbeScratch (frame s) (applyStackWords s (lossWrites s)) h.mem := hMem ▸ gScratch
    obtain ⟨u, call, uPC, uAlive, uSP, uConn, uMin, uScratch⟩ :=
      anti_call_execution_equal base s h entry hScratch hPC hAlive (hSP.trans gSP)
        ((hKeep 19 (by decide) (by decide)).trans gConn) (hArg0.trans gConn) hArg1
    refine ⟨u, ?_, uPC, uAlive, uSP, uConn, uMin.trans (if_pos enable).symm, uScratch⟩
    simpa only [gateEvents, publicAntiPart, ← hi, ← hr, if_pos enable, List.append_assoc] using
      ((liftTimer gate).append (liftTimer prep)).append call
  · rw [if_neg (fun h => enable (elig.mp h))] at gPC
    refine ⟨g, ?_, gPC, gAlive, gSP, gConn,
      ((gKeep 21 (by decide)).trans unsetCandidate).trans (if_neg enable).symm, gScratch⟩
    simpa only [gateEvents, publicAntiPart, ← hi, ← hr, if_neg enable, List.append_nil] using liftTimer gate

private theorem stableRecovery (base : Word) (s u : State) (e : TimerExecutionEntry base s)
    (scratch : ProbeScratch (frame s) (applyStackWords s (lossWrites s)) u.mem)
    (conn : ptr u 19 = ptr s 0) (clock : Word) :
    recovery u.mem.read64 (ptr u 19) clock =
      { recovery s.mem.read64 (ptr s 0) (ptr s 1) with now := u.mem.read64 clock } := by
  have packet (space : Space) (off : Word)
      (h : off = spaceLossOffset ∨ off = spaceFlightOffset ∨ off = spaceSentOffset) :
      u.mem.read64 (Quic.SetLossTimer.spaceBase (ptr s 0) space + off) =
        s.mem.read64 (Quic.SetLossTimer.spaceBase (ptr s 0) space + off) := by
    unfold Quic.SetLossTimer.spaceBase
    rw [BitVec.add_assoc]
    apply readConnection e scratch
    rcases h with rfl | rfl | rfl <;> cases space <;> decide +kernel
  rw [conn]
  simp only [recovery, readConnection e scratch stateOffset (by decide),
    readConnection e scratch roleOffset (by decide), readConnection e scratch flagsOffset (by decide),
    readConnection e scratch smoothOffset (by decide), readConnection e scratch varianceOffset (by decide),
    readConnection e scratch delayOffset (by decide), readConnection e scratch countOffset (by decide)]
  congr
  funext space
  rw [packet space _ (Or.inl rfl), packet space _ (Or.inr (Or.inl rfl)),
    packet space _ (Or.inr (Or.inr rfl))]

theorem timer_schedule_equal : TimerScheduleExpected := by
  intro base s entry
  let i := inputsAt s.mem.read64 (ptr s 0) (ptr s 1)
  let r := i.recovery
  have hi : i = inputsAt s.mem.read64 (ptr s 0) (ptr s 1) := rfl
  have hr : r = i.recovery := rfl
  have dispatch {u : State} (ran : LinkedFetched base s (beforeCommit base s) u)
      (ready : u.pc = addr base 107) (alive : u.status = .Running) (stack : u.sp = frame s)
      (conn : ptr u 19 = ptr s 0) (candidate : ptr u 21 = scanSelection i)
      (scratch : ProbeScratch (frame s) (applyStackWords s (lossWrites s)) u.mem) :
      ∃ m t, LinkedFetched base s (beforeCommit base s ++ commitTail base s) t ∧
        ProbeScratch (frame s) (applyStackWords s (lossWrites s)) m ∧
        t.mem = m.write64 (ptr s 0 + lossTimerOffset) (choose i) ∧
        t.pc = ptr s 30 ∧ t.sp = s.sp ∧ t.status = .Running ∧ ptr t 0 = (reference i).1 ∧
        ptr t 19 = ptr s 19 ∧ ptr t 20 = ptr s 20 ∧ ptr t 21 = ptr s 21 ∧
        ptr t 22 = ptr s 22 ∧ ptr t 29 = ptr s 29 ∧ ptr t 30 = ptr s 30 := by
    obtain ⟨t, finish, mem, ret, sp, live, status, x19, x20, x21, x22, x29, x30⟩ :=
      finalPart base s u entry scratch ready alive stack conn
    rw [candidate, scanSelection_equal] at mem
    have events : finishTrace base u = commitTail base s := by
      simp only [finishTrace, commitTail, timerWordAddress, stack, conn]
    exact ⟨u.mem, t, ran.append (liftTimer (events ▸ finish)), scratch,
      mem, ret, sp, live, status, x19, x20, x21, x22, x29, x30⟩
  obtain ⟨a, scanned, aPC, aAlive, aSP, aConn, _, aMin, aMem⟩ :=
    loss_scan_schedule_equal base s entry.toLossScanEntry
  change ptr a 21 = lossMinimum r at aMin
  have aScratch : ProbeScratch (frame s) (applyStackWords s (lossWrites s)) a.mem := aMem ▸ .same _
  have state : a.mem.read64 (lossGateAddress a) = r.state := by
    unfold lossGateAddress
    rw [aConn]
    exact readConnection entry aScratch stateOffset (by decide)
  have stateReadable : a.mem.canRead (lossGateAddress a) 8 = true := by
    unfold lossGateAddress
    rw [aConn]
    exact intactCanRead _ aScratch (entry.connReadable _ (by simp [connectionReadSlots, stateOffset]))
  obtain ⟨b, gate, bPC, bAlive, bMem, bSP, bKeep⟩ :=
    lossGate base a (loadedTimer entry aScratch) aAlive aPC (fun _ => stateReadable)
  rw [aMin, state] at bPC
  have bConn := (bKeep 19 (by decide)).trans aConn
  have bMin := (bKeep 21 (by decide)).trans aMin
  have bScratch : ProbeScratch (frame s) (applyStackWords s (lossWrites s)) b.mem := bMem ▸ aScratch
  have gateEvents : lossGateTrace base a = publicLossGate base (ptr s 0) (lossMinimum r) := by
    unfold lossGateTrace publicLossGate
    rw [aMin, lossGateAddress, aConn]
    rfl
  have bRan := scanned.append (liftTimer (gateEvents ▸ gate))
  have bSP := bSP.trans aSP
  by_cases skip : lossMinimum r ≠ unset ∨ 3 ≤ r.state.toNat
  · have noScan : ¬(lossMinimum r = unset ∧ r.state.toNat < 3) :=
      fun h => skip.elim (fun z => z h.1) (fun z => (Nat.not_le.mpr h.2) z)
    rw [if_neg noScan] at bPC
    have ran : LinkedFetched base s (beforeCommit base s) b := by
      simpa only [beforeCommit, ← hi, ← hr, if_pos skip, List.append_nil] using bRan
    exact dispatch ran bPC bAlive bSP bConn
      (bMin.trans (by unfold scanSelection; rw [if_pos skip])) bScratch
  have noLoss : lossMinimum r = unset := Classical.byContradiction (fun h => skip (Or.inl h))
  have openState : r.state.toNat < 3 := Nat.lt_of_not_ge (fun h => skip (Or.inr h))
  rw [if_pos ⟨noLoss, openState⟩] at bPC
  have readB (off : Word) (leased : ptr s 0 + off ∈ readSlots (ptr s 0)) :
      b.mem.canRead (ptr b 19 + off) 8 = true := by
    rw [bConn]
    exact intactCanRead _ bScratch (entry.additionalReadable _ leased)
  obtain ⟨c, credit, cPC, cAlive, cMem, cSP, cKeep⟩ :=
    amplificationGate base b (loadedTimer entry bScratch) bAlive bPC
      (readB _ (by simp [readSlots, connectionReadSlots]))
      (fun _ => readB _ (by simp [readSlots, connectionReadSlots]))
      (fun _ _ => ⟨readB _ (by simp [readSlots]), readB _ (by simp [readSlots])⟩)
  have creditChoice : amplificationBlocked (inputsAt b.mem.read64 (ptr b 19) 0) ↔
      amplificationBlocked i := by
    unfold amplificationBlocked inputsAt
    rw [stableRecovery base s b entry bScratch bConn 0, bConn,
      readConnection entry bScratch receiveOffset (by decide),
      readConnection entry bScratch transmitOffset (by decide)]
    rfl
  have cConn := (cKeep 19 (Or.inr (by decide))).trans bConn
  have cMin := (cKeep 21 (Or.inr (by decide))).trans (bMin.trans noLoss)
  have cScratch : ProbeScratch (frame s) (applyStackWords s (lossWrites s)) c.mem := cMem ▸ bScratch
  have cSP := cSP.trans bSP
  have creditEvents : amplificationTrace base (ptr b 19)
      (inputsAt b.mem.read64 (ptr b 19) 0).recovery.role
      (inputsAt b.mem.read64 (ptr b 19) 0).recovery.flags =
      amplificationTrace base (ptr s 0) r.role r.flags := by
    have same := stableRecovery base s b entry bScratch bConn 0
    change amplificationTrace base (ptr b 19) (recovery b.mem.read64 (ptr b 19) 0).role
      (recovery b.mem.read64 (ptr b 19) 0).flags = _
    rw [same, bConn]
    rfl
  have cRan := bRan.append (liftTimer (creditEvents ▸ credit))
  by_cases blocked : amplificationBlocked i
  · rw [if_pos (creditChoice.mpr blocked)] at cPC
    have ran : LinkedFetched base s (beforeCommit base s) c := by
      simpa only [beforeCommit, ← hi, ← hr, if_neg skip, if_pos blocked, List.append_nil, List.append_assoc] using cRan
    exact dispatch ran cPC cAlive cSP cConn
      (cMin.trans (by unfold scanSelection; rw [if_neg skip, if_pos blocked])) cScratch
  rw [if_neg (fun h => blocked (creditChoice.mp h))] at cPC
  obtain ⟨d, reset, dPC, dAlive, dMem, dSP, dIndex, dKeep⟩ :=
    reset_scan_equal base c (loadedTimer entry cScratch) cAlive cPC
  have dConn := (dKeep 19 (by decide)).trans cConn
  have dScratch : ProbeScratch (frame s) (applyStackWords s (lossWrites s)) d.mem := dMem ▸ cScratch
  have dSP := dSP.trans cSP
  have dMin := (dKeep 21 (by decide)).trans cMin
  obtain ⟨e, probes, _, ePC, eAlive, eSP, eConn, _, eMin, eChanges, ePacket⟩ :=
    probe_scan_schedule_equal base d
      (probeEntryAt base s d entry dScratch dPC dAlive dSP dConn dIndex dMin)
  have stable := stableRecovery base s d entry dScratch dConn 0
  have dProbe (space : Space) : probeState d space = flightDeadline r space := by
    unfold probeState
    rw [stable]
    rfl
  rw [dProbe .application, dProbe .handshake, dProbe .initial] at eMin
  change ptr e 21 = probeMinimum r at eMin
  have eConn := eConn.trans dConn
  rw [dConn] at ePacket
  have eScratch := scratchJoin dScratch (dSP ▸ eChanges)
  have eSP := eSP.trans dSP
  have probeEvents : publicProbeScan base d =
      (publicProbeSpace base (frame s) (ptr s 0) r.flags r .initial ++
       publicProbeSpace base (frame s) (ptr s 0) r.flags r .handshake ++
       publicProbeSpace base (frame s) (ptr s 0) r.flags r .application) := by
    have flags := readConnection entry dScratch flagsOffset (by decide)
    have stable' := stable
    rw [dConn] at stable'
    simp only [publicProbeScan, dSP, dConn, stable', flags]
    rfl
  have eRan := (cRan.append (liftTimer reset)).append (probeEvents ▸ probes)
  obtain ⟨f, minimum, fPC, fAlive, fMem, fSP, fKeep⟩ :=
    minimumGate base e (loadedTimer entry eScratch) eAlive ePC
  rw [eMin] at fPC
  have fMin := (fKeep 21).trans eMin
  have fConn := (fKeep 19).trans eConn
  have fPacket := (fKeep 22).trans ePacket
  have fSP := fSP.trans eSP
  have fScratch : ProbeScratch (frame s) (applyStackWords s (lossWrites s)) f.mem := fMem ▸ eScratch
  have fRan := eRan.append (liftTimer minimum)
  by_cases noDeadline : probeMinimum r = unset
  · rw [if_pos noDeadline] at fPC
    obtain ⟨u, ran, uPC, uAlive, uSP, uConn, uMin, uScratch⟩ :=
      antiPart base s f entry fScratch fPC fAlive fSP fConn fPacket (fMin.trans noDeadline)
    have done : LinkedFetched base s (beforeCommit base s) u := by
      simpa only [beforeCommit, publicProbePart, ← hi, ← hr, if_neg skip, if_neg blocked, if_pos noDeadline,
        List.append_assoc] using fRan.append ran
    exact dispatch done uPC uAlive uSP uConn (uMin.trans (by
      unfold scanSelection
      rw [if_neg skip, if_neg blocked, noDeadline]
      simp only [true_and]
      rfl)) uScratch
  · rw [if_neg noDeadline] at fPC
    have done : LinkedFetched base s (beforeCommit base s) f := by
      simpa only [beforeCommit, publicProbePart, ← hi, ← hr, if_neg skip, if_neg blocked, if_neg noDeadline,
        List.append_nil, List.append_assoc] using fRan
    exact dispatch done fPC fAlive fSP fConn (fMin.trans (by
      unfold scanSelection
      rw [if_neg skip, if_neg blocked, if_neg (fun h => noDeadline h.1)])) fScratch

theorem timer_execution_equal : TimerExecutionExpected := by
  intro base s entry
  obtain ⟨m, t, ran, rest⟩ := timer_schedule_equal base s entry
  exact ⟨_, m, t, ran, rest⟩

end Quic.SetLossTimer.RFC9002.ARM64
