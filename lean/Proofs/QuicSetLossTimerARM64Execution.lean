import Expected.QuicSetLossTimerARM64Schedule
import Proofs.QuicSetLossTimerARM64LossScan
import Proofs.QuicSetLossTimerARM64LossGate
import Proofs.QuicSetLossTimerARM64AntiFinish
import Proofs.QuicSetLossTimerARM64Finish

namespace Quic.SetLossTimer.ARM64

open Arm64
open Quic.PTOPeriod (apart connectionSize smoothOffset varianceOffset delayOffset countOffset)
open Quic.PTOPeriod.ARM64 (addr ptr)
open Quic.CloseTimer.ARM64 (frameRead statePerm subApart apartSymm separateOffset
  write64_readOutside word_roundtrip)

set_option maxRecDepth 6000
set_option maxHeartbeats 500000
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
    Quic.PTOPeriod.ARM64.HasImage (ptoBase base) m :=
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
    (pc : u.pc = addr base 88) (running : u.status = .Running)
    (stack : u.sp = frame s) (conn : ptr u 19 = ptr s 0) :
    ∃ t, Fetched (program base) u (finishTrace base u) t ∧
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

private theorem lossGateBound (s : State) (base : Word) : (lossGateTrace base s).length ≤ 6 := by
  unfold lossGateTrace
  split
  · simp
  · split <;> simp

private theorem antiEntryAt (base : Word) (s u : State) (e : TimerExecutionEntry base s)
    (scratch : ProbeScratch (frame s) (applyStackWords s (lossWrites s)) u.mem)
    (pc : u.pc = addr base 63) (running : u.status = .Running)
    (stack : u.sp = frame s) (conn : ptr u 19 = ptr s 0) :
    AntiFinishEntry base u := by
  have read (p : Word) (h : s.mem.canRead p 8 = true) : u.mem.canRead p 8 = true :=
    intactCanRead p scratch h
  have write (p : Word) (h : s.mem.canWrite p 8 = true) : u.mem.canWrite p 8 = true :=
    intactCanWrite p scratch h
  have clock : savedClockAddress u = ptr s 1 := by
    unfold savedClockAddress
    rw [stack]
    exact savedWords s 8 (by decide) scratch
  refine ⟨loadedTimer e scratch, loadedPeriod e scratch, pc, running, ?_, conn ▸ e.connExtent,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [stack]; exact frameAligned s e.stackAlignment
  · rw [stack]; exact e.inputExtent
  · rw [stack]; exact e.outputExtent
  · rw [stack, conn]; exact e.connectionSeparate
  · rw [stack, clock]; exact e.clockSeparate
  · rw [stack]; exact slotSeparate e.codeSeparation (j := 48) (by decide)
  · rw [stack]; exact slotSeparate e.codeSeparation (j := 56) (by decide)
  · rw [stack]; exact slotSeparate e.periodSeparate (j := 48) (by decide)
  · rw [stack]; exact slotSeparate e.periodSeparate (j := 56) (by decide)
  · rw [stack]; exact write _ (e.frameWritable 6)
  · rw [stack]; exact write _ (e.frameWritable 7)
  · rw [stack]; exact read _ e.slotRead
  · rw [stack]; exact read _ e.slotOutputRead
  · rw [stack]; exact read _ (e.frameReadable 8)
  · rw [clock]; exact read _ e.readClock
  · unfold serverAddress; rw [conn]; exact read _ (e.connReadable _ (by simp [connectionReadSlots, roleOffset]))
  · unfold probeFlagsAddress; rw [conn]; exact read _ (e.connReadable _ (by simp [connectionReadSlots, flagsOffset]))
  · intro off h
    rw [conn]
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl <;>
      exact read _ (e.connReadable _ (by simp [connectionReadSlots]))

private theorem probeEntryAt (base : Word) (s u : State) (e : TimerExecutionEntry base s)
    (scratch : ProbeScratch (frame s) (applyStackWords s (lossWrites s)) u.mem)
    (pc : u.pc = addr base 27) (running : u.status = .Running)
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

private def procedureMinimum (r : Recovery) (candidate : Word) : Word :=
  if candidate = unset ∧ r.role = 0 ∧ r.confirmed = false then
    probeDeadline r .initial r.now
  else candidate

private theorem flightStable (base : Word) (s u : State) (e : TimerExecutionEntry base s)
    (scratch : ProbeScratch (frame s) (applyStackWords s (lossWrites s)) u.mem)
    (conn : ptr u 19 = ptr s 0) (space : Space) :
    probeState u space = flightDeadline (recovery s.mem.read64 (ptr s 0) (ptr s 1)) space := by
  have fields (offset : Word) (off : offset = spaceFlightOffset ∨ offset = spaceSentOffset) :
      u.mem.read64 (Quic.SetLossTimer.spaceBase (ptr u 19) space + offset) =
      s.mem.read64 (Quic.SetLossTimer.spaceBase (ptr s 0) space + offset) := by
    unfold Quic.SetLossTimer.spaceBase
    rw [conn, BitVec.add_assoc]
    exact readConnection e scratch _ (packetField space offset off)
  have f := fields spaceFlightOffset (Or.inl rfl)
  have sent := fields spaceSentOffset (Or.inr rfl)
  unfold probeState flightDeadline probeDeadline recovery Recovery.confirmed
  simp only
  rw [f, sent, conn, readConnection e scratch flagsOffset (by decide),
    readConnection e scratch smoothOffset (by decide),
    readConnection e scratch varianceOffset (by decide),
    readConnection e scratch delayOffset (by decide),
    readConnection e scratch countOffset (by decide)]

private theorem candidateStable (base : Word) (s u : State) (e : TimerExecutionEntry base s)
    (scratch : ProbeScratch (frame s) (applyStackWords s (lossWrites s)) u.mem)
    (stack : u.sp = frame s) (conn : ptr u 19 = ptr s 0) :
    antiCandidate u = procedureMinimum (recovery s.mem.read64 (ptr s 0) (ptr s 1)) (ptr u 21) := by
  let r := recovery s.mem.read64 (ptr s 0) (ptr s 1)
  have clockSaved : savedClockAddress u = ptr s 1 := by
    unfold savedClockAddress
    rw [stack]
    exact savedWords s 8 (by decide) scratch
  have eligible : antiEligible u ↔ ptr u 21 = unset ∧ r.role = 0 ∧ r.confirmed = false := by
    unfold antiEligible serverAddress probeFlagsAddress
    rw [conn]
    change (ptr u 21 = unset ∧ u.mem.read64 (ptr s 0 + roleOffset) = 0#64 ∧
      u.mem.read64 (ptr s 0 + flagsOffset) &&& 8#64 = 0#64) ↔ _
    rw [readConnection e scratch roleOffset (by decide), readConnection e scratch flagsOffset (by decide),
      flagsConfirmed]
    rfl
  unfold antiCandidate procedureMinimum
  by_cases allowed : antiEligible u
  · rw [if_pos allowed, if_pos (eligible.mp allowed)]
    unfold probeDeadline recovery
    simp only
    rw [clockSaved, conn, intactRead _ scratch e.clockSeparate,
      readConnection e scratch smoothOffset (by decide),
      readConnection e scratch varianceOffset (by decide),
      readConnection e scratch delayOffset (by decide),
      readConnection e scratch countOffset (by decide)]
  · rw [if_neg allowed, if_neg (fun h => allowed (eligible.mpr h))]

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

private theorem probePart (base : Word) (s u : State) (e : TimerExecutionEntry base s)
    (scratch : ProbeScratch (frame s) (applyStackWords s (lossWrites s)) u.mem)
    (pc : u.pc = addr base 27) (alive : u.status = .Running) (stack : u.sp = frame s)
    (conn : ptr u 19 = ptr s 0) (index : ptr u 20 = 0) (empty : ptr u 21 = unset) :
    let r := recovery s.mem.read64 (ptr s 0) (ptr s 1)
    let trace := publicProbePart base (frame s) (ptr s 0) (ptr s 1) r
    ∃ t, LinkedFetched base u trace t ∧ trace.length ≤ 266 ∧
      t.pc = addr base 88 ∧ t.status = .Running ∧ t.sp = frame s ∧ ptr t 19 = ptr s 0 ∧
      ptr t 21 = procedureMinimum r (earlier (flightDeadline r .application)
        (earlier (flightDeadline r .handshake) (flightDeadline r .initial))) ∧
      ProbeScratch (frame s) (applyStackWords s (lossWrites s)) t.mem := by
  obtain ⟨v, scan, scanLen, vPC, vAlive, vSP, vConn, _, vMin, vMem⟩ :=
    probe_scan_schedule_equal base u (probeEntryAt base s u e scratch pc alive stack conn index empty)
  rw [flightStable base s u e scratch conn .application, flightStable base s u e scratch conn .handshake,
    flightStable base s u e scratch conn .initial] at vMin
  have vScratch : ProbeScratch (frame s) (applyStackWords s (lossWrites s)) v.mem := by
    rw [stack] at vMem
    exact scratchJoin scratch vMem
  have vStack := vSP.trans stack
  have vConn' := vConn.trans conn
  obtain ⟨t, after, tailLen, tPC, tAlive, tSP, tConn, result, tMem⟩ :=
    anti_finish_schedule_equal base v (antiEntryAt base s v e vScratch vPC vAlive vStack vConn')
  let r := recovery s.mem.read64 (ptr s 0) (ptr s 1)
  have probes : publicProbeScan base u =
      publicProbeSpace base (frame s) (ptr s 0) r.flags r .initial ++
      publicProbeSpace base (frame s) (ptr s 0) r.flags r .handshake ++
      publicProbeSpace base (frame s) (ptr s 0) r.flags r .application := by
    unfold publicProbeScan
    dsimp only
    rw [stableRecovery base s u e scratch conn 0, stack, conn,
      readConnection e scratch flagsOffset (by decide)]
    rfl
  rw [probes] at scan scanLen
  have saved : savedClockAddress v = ptr s 1 := by
    unfold savedClockAddress
    rw [vStack]
    exact savedWords s 8 (by decide) vScratch
  have anti : antiFinishTrace base v =
      publicAntiFinish base (frame s) (ptr s 0) (ptr s 1) (publicFlights r) r.role r.flags r := by
    unfold antiFinishTrace serverAddress probeFlagsAddress
    rw [stableRecovery base s v e vScratch vConn', saved, vStack, vConn', vMin,
      show (16 : Word) = roleOffset from rfl, show (72 : Word) = flagsOffset from rfl,
      readConnection e vScratch roleOffset (by decide), readConnection e vScratch flagsOffset (by decide),
      intactRead _ vScratch e.clockSeparate]
    rfl
  rw [anti] at after tailLen
  rw [candidateStable base s v e vScratch vStack vConn', vMin] at result
  rw [vStack] at tMem
  refine ⟨t, scan.append after, ?_, tPC, tAlive, tSP.trans vStack,
    tConn.trans vConn', result, scratchJoin vScratch tMem⟩
  change (publicProbePart base (frame s) (ptr s 0) (ptr s 1) r).length ≤ 266
  simp only [publicProbePart, List.length_append] at *
  omega

theorem timer_schedule_equal : TimerScheduleExpected := by
  intro base s entry
  let r := recovery s.mem.read64 (ptr s 0) (ptr s 1)
  let minimum := earlier (r.space .application).lossTime
    (earlier (r.space .handshake).lossTime (r.space .initial).lossTime)
  obtain ⟨a, scanned, aPC, aAlive, aSP, aConn, aIndex, aMin, aMem⟩ :=
    loss_scan_schedule_equal base s entry.toLossScanEntry
  change ptr a 21 = minimum at aMin
  have aScratch : ProbeScratch (frame s) (applyStackWords s (lossWrites s)) a.mem := aMem ▸ .same _
  have connectionState : a.mem.read64 (lossGateAddress a) = r.state := by
    unfold lossGateAddress
    rw [aConn]
    exact readConnection entry aScratch stateOffset (by decide)
  have stateReadable : a.mem.canRead (lossGateAddress a) 8 = true := by
    unfold lossGateAddress
    rw [aConn]
    exact intactCanRead _ aScratch (entry.connReadable _ (by simp [connectionReadSlots, stateOffset]))
  obtain ⟨b, gate, gatePC, bAlive, gateMem, gateSP, bIndex, gateKeep⟩ :=
    loss_gate_equal base a (loadedTimer entry aScratch) aAlive aPC (fun _ => stateReadable)
  have bConn := (gateKeep 19 (by decide) (by decide)).trans aConn
  have bMin := (gateKeep 21 (by decide) (by decide)).trans aMin
  have bScratch : ProbeScratch (frame s) (applyStackWords s (lossWrites s)) b.mem := gateMem ▸ aScratch
  have bSP := gateSP.trans aSP
  let gateTrace := lossGateTrace base a
  have ranGate : LinkedFetched base a gateTrace b := by
    simpa only [List.append_nil, gateTrace] using LinkedFetched.timer gate (.done b)
  have gatePublic : gateTrace = publicLossGate base (ptr s 0) minimum r.state := by
    unfold gateTrace lossGateTrace publicLossGate
    rw [connectionState, aMin]
    rw [lossGateAddress, aConn]
    rfl
  have scanLen : (lossScanTrace base s).length = 68 := by rfl
  let prefixTrace := lossScanTrace base s ++ gateTrace
  have prefixRun : LinkedFetched base s prefixTrace b := scanned.append ranGate
  have prefixLen : prefixTrace.length ≤ 74 := by
    have bound : gateTrace.length ≤ 6 := lossGateBound a base
    rw [show prefixTrace = lossScanTrace base s ++ gateTrace from rfl, List.length_append]
    omega
  have pcMin : b.pc = addr base (if minimum = unset ∧ r.state.toNat < 3 then 27 else 88) := by
    rwa [aMin, connectionState] at gatePC
  have full {u : State} (trace : List Event) (ran : LinkedFetched base s trace u)
      (bound : trace.length ≤ 340)
      (ready : u.pc = addr base 88) (alive : u.status = .Running) (stack : u.sp = frame s)
      (conn : ptr u 19 = ptr s 0) (candidate : ptr u 21 = choose r)
      (scratch : ProbeScratch (frame s) (applyStackWords s (lossWrites s)) u.mem) :
      ∃ m t, LinkedFetched base s (trace ++ commitTail base s) t ∧ trace.length ≤ 340 ∧
        ProbeScratch (frame s) (applyStackWords s (lossWrites s)) m ∧
        t.mem = m.write64 (ptr s 0 + lossTimerOffset) (choose r) ∧
        t.pc = ptr s 30 ∧ t.sp = s.sp ∧ t.status = .Running ∧ ptr t 0 = (reference r).1 ∧
        ptr t 19 = ptr s 19 ∧ ptr t 20 = ptr s 20 ∧ ptr t 21 = ptr s 21 ∧
        ptr t 22 = ptr s 22 ∧ ptr t 29 = ptr s 29 ∧ ptr t 30 = ptr s 30 := by
    obtain ⟨t, finish, mem, ret, sp, running, status, x19, x20, x21, x22, x29, x30⟩ :=
      finalPart base s u entry scratch ready alive stack conn
    have done : LinkedFetched base u (commitTail base s) t := by
      have sameTail : finishTrace base u = commitTail base s := by
        simp only [finishTrace, commitTail, timerWordAddress, stack, conn]
      simpa only [List.append_nil, sameTail] using LinkedFetched.timer finish (.done t)
    rw [candidate] at mem
    exact ⟨u.mem, t, ran.append done, bound, scratch,
      mem, ret, sp, running, status, x19, x20, x21, x22, x29, x30⟩
  by_cases scan : minimum = unset ∧ r.state.toNat < 3
  · have pc : b.pc = addr base 27 := by simpa only [scan, if_true] using pcMin
    have index : ptr b 20 = 0 := by
      apply bIndex
      rwa [aMin, connectionState]
    obtain ⟨u, executed, tailLen, uPC, uAlive, uSP, uConn, selected, scratch⟩ :=
      probePart base s b entry bScratch pc bAlive bSP bConn index (bMin.trans scan.1)
    have wanted : ptr u 21 = choose r := by
      have h : ¬(minimum ≠ unset ∨ 3 ≤ r.state.toNat) :=
        fun disj => disj.elim (fun h => h scan.1) (fun h => Nat.not_le.mpr scan.2 h)
      unfold choose
      change ptr u 21 = if minimum ≠ unset ∨ 3 ≤ r.state.toNat then minimum else _
      rw [if_neg h]
      exact selected
    have publicPath : beforeCommit base s = prefixTrace ++ publicProbePart base (frame s) (ptr s 0) (ptr s 1) r := by
      simp only [beforeCommit, r, minimum, if_pos scan, prefixTrace, gatePublic]
    rw [publicPath]
    apply full _ (prefixRun.append executed) _ uPC uAlive uSP uConn wanted scratch
    simp only [List.length_append]
    omega
  · have pc : b.pc = addr base 88 := by simpa only [scan, if_false] using pcMin
    have stop : minimum ≠ unset ∨ 3 ≤ r.state.toNat := by
      by_cases set : minimum = unset
      · exact Or.inr (Nat.le_of_not_gt (fun h => scan ⟨set,h⟩))
      · exact Or.inl set
    have wanted : ptr b 21 = choose r := by
      unfold choose
      change ptr b 21 = if minimum ≠ unset ∨ 3 ≤ r.state.toNat then minimum else _
      rw [if_pos stop]
      exact bMin
    have publicPath : beforeCommit base s = prefixTrace := by
      simp only [beforeCommit, r, minimum, if_neg scan, List.append_nil, prefixTrace, gatePublic]
    rw [publicPath]
    exact full prefixTrace prefixRun (by omega) pc bAlive bSP bConn wanted bScratch

theorem timer_commit_order_equal : CommitOrderExpected := by
  intro base s entry
  obtain ⟨m, t, fetched, length, rest⟩ := timer_schedule_equal base s entry
  exact ⟨beforeCommit base s, m, t, fetched, length, rest⟩


theorem timer_execution_equal : TimerExecutionExpected := by
  intro base s entry
  obtain ⟨before, m, t, fetched, length, results⟩ := timer_commit_order_equal base s entry
  refine ⟨before ++ commitTail base s, m, t, fetched, ?_, results⟩
  simp only [List.length_append, show (commitTail base s).length = 6 from rfl]
  omega


end Quic.SetLossTimer.ARM64
