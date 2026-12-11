import Proofs.QuicConnCloseARM64
import Proofs.QuicCloseTimerARM64Equal

namespace Quic.ConnClose.ARM64

open Arm64
open Quic.PTOPeriodUncapped (apart connectionSize countOffset smoothOffset varianceOffset delayOffset)
open Quic.PTOPeriodUncapped.ARM64 (addr ptr ambient)
open Quic.CloseTimer.ARM64 (frameImage subApart separateOffset apartSymm
  write64_readOutside frameRead statePerm)
set_option maxRecDepth 5000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

private theorem storeSep {b n} (s : State) (h : apart b n (ptr s 0) connectionSize) :
    ∀ st ∈ prefixStores s, apart b n st.1 8 := by
  have sub (k : Nat) (hk : k + 8 ≤ connectionSize) :
      apart b n (ptr s 0 + BitVec.ofNat 64 k) 8 := by
    simpa only [BitVec.add_zero] using subApart h (i := 0) (j := k) (m := n) (n := 8) (by omega) hk
  intro w hw
  by_cases c : priorReason s = 0#64
  · simp [prefixStores, errorStores, reasonStores, c] at hw
    rcases hw with rfl | rfl | rfl | rfl <;>
      first | exact sub 80 (by decide) | exact sub 88 (by decide) |
              exact sub 8 (by decide) | exact sub 72 (by decide) |
              exact sub 80 (by omega) | exact sub 88 (by omega) |
              exact sub 8 (by omega) | exact sub 72 (by omega)
  · simp [prefixStores, errorStores, reasonStores, c] at hw
    rcases hw with rfl | rfl | rfl <;>
      first | exact sub 80 (by decide) | exact sub 8 (by decide) | exact sub 72 (by decide) |
              exact sub 80 (by omega) | exact sub 8 (by omega) | exact sub 72 (by omega)

private theorem inputStable (s : State) (i : Nat) (low : 96 ≤ i) (high : i + 8 ≤ 2^64) :
    (prefixMemory s).read64 (ptr s 0 + BitVec.ofNat 64 i) =
      s.mem.read64 (ptr s 0 + BitVec.ofNat 64 i) := by
  apply readStable
  have against (k : Nat) (hk : k + 8 ≤ i) :
      apart (ptr s 0 + BitVec.ofNat 64 i) 8 (ptr s 0 + BitVec.ofNat 64 k) 8 :=
    apartSymm (separateOffset _ hk high)
  intro w hw
  by_cases c : priorReason s = 0#64
  · simp [prefixStores, errorStores, reasonStores, c] at hw
    rcases hw with rfl | rfl | rfl | rfl <;>
      first | exact against 80 (by decide) | exact against 88 (by decide) |
              exact against 8 (by decide) | exact against 72 (by decide) |
              exact against 80 (by omega) | exact against 88 (by omega) |
              exact against 8 (by omega) | exact against 72 (by omega)
  · simp [prefixStores, errorStores, reasonStores, c] at hw
    rcases hw with rfl | rfl | rfl <;>
      first | exact against 80 (by decide) | exact against 8 (by decide) | exact against 72 (by decide) |
              exact against 80 (by omega) | exact against 8 (by omega) | exact against 72 (by omega)

private theorem timerEntry {base s t} (e : Entry base s) (saved : Saved s t)
    (pc : t.pc = timerBase base) (conn : ptr t 0 = ptr s 0) (clock : ptr t 1 = ptr s 1)
    (mem : t.mem = prefixMemory s) :
    Quic.CloseTimer.ARM64.Entry (timerBase base) t := by
  have sp : t.sp = s.sp := saved.1
  have stack : Quic.CloseTimer.ARM64.stackBase t = Quic.CloseTimer.ARM64.stackBase s := congrArg (· - 48) sp
  have old := e.timer
  refine {
    image := ?_, ptoImage := ?_, pc := pc, running := saved.2.1,
    alignedStack := sp ▸ old.alignedStack, stackLarge := sp ▸ old.stackLarge,
    alignedReturn := saved.2.2.2.1 ▸ old.alignedReturn, connExtent := conn ▸ old.connExtent,
    clockExtent := clock ▸ old.clockExtent, connClock := ?_, connStack := ?_, clockStack := ?_,
    codeStack := stack ▸ old.codeStack, ptoStack := stack ▸ old.ptoStack,
    codeConn := conn ▸ old.codeConn, ptoConn := conn ▸ old.ptoConn,
    readClock := ?_, readVariance := ?_, readSmooth := ?_, readDelay := ?_, readCount := ?_,
    writeCount := ?_, writeClose := ?_, writeLoss := ?_, writePing := ?_,
    readStack := ?_, writeStack := ?_ }
  · rw [mem]
    exact frameImage s.mem (prefixStores s) old.image (storeSep s old.codeConn)
  · rw [mem]
    exact frameImage s.mem (prefixStores s) old.ptoImage (storeSep s old.ptoConn)
  · rw [conn, clock]; exact old.connClock
  · rw [conn, stack]; exact old.connStack
  · rw [clock, stack]; exact old.clockStack
  · rw [mem, clock]; exact frameRead _ _ _ _ old.readClock
  · rw [mem, conn]; exact frameRead _ _ _ _ old.readVariance
  · rw [mem, conn]; exact frameRead _ _ _ _ old.readSmooth
  · rw [mem, conn]; exact frameRead _ _ _ _ old.readDelay
  · rw [mem, conn]; exact frameRead _ _ _ _ old.readCount
  · rw [mem, conn]; exact (statePerm _ _ _ _).trans old.writeCount
  · rw [mem, conn]; exact (statePerm _ _ _ _).trans old.writeClose
  · rw [mem, conn]; exact (statePerm _ _ _ _).trans old.writeLoss
  · rw [mem, conn]; exact (statePerm _ _ _ _).trans old.writePing
  · intro i; rw [mem, stack]; exact frameRead _ _ _ _ (old.readStack i)
  · intro i; rw [mem, stack]; exact (statePerm _ _ _ _).trans (old.writeStack i)

theorem stableTiming {base s t} (e : Entry base s)
    (conn : ptr t 0 = ptr s 0) (clock : ptr t 1 = ptr s 1) (mem : t.mem = prefixMemory s) :
    Quic.CloseTimer.ARM64.ptoInputs t = Quic.CloseTimer.ARM64.ptoInputs s ∧
      Quic.CloseTimer.ARM64.snapshot t = Quic.CloseTimer.ARM64.snapshot s := by
  constructor
  · unfold Quic.CloseTimer.ARM64.ptoInputs
    rw [mem, conn]
    have rs : (prefixMemory s).read64 (ptr s 0 + smoothOffset) = s.mem.read64 (ptr s 0 + smoothOffset) :=
      inputStable s 2272 (by decide) (by decide)
    have rv : (prefixMemory s).read64 (ptr s 0 + varianceOffset) = s.mem.read64 (ptr s 0 + varianceOffset) :=
      inputStable s 2280 (by decide) (by decide)
    have rd : (prefixMemory s).read64 (ptr s 0 + delayOffset) = s.mem.read64 (ptr s 0 + delayOffset) :=
      inputStable s 2096 (by decide) (by decide)
    rw [rs, rv, rd]
  · unfold Quic.CloseTimer.ARM64.snapshot
    rw [mem, clock]
    exact readStable _ _ _ (storeSep s (apartSymm e.timer.connClock))

private theorem composeMemory {base s t} (e : Entry base s) (saved : Saved s t)
    (old : ¬ 3 ≤ (lifecycle s).toNat)
    (conn : ptr t 0 = ptr s 0) (clock : ptr t 1 = ptr s 1) (mem : t.mem = prefixMemory s) :
    Quic.CloseTimer.ARM64.expectedMemory t = expectedMemory s := by
  have timing := stableTiming e conn clock mem
  have stack : Quic.CloseTimer.ARM64.stackBase t = Quic.CloseTimer.ARM64.stackBase s :=
    congrArg (· - 48) saved.1
  unfold Quic.CloseTimer.ARM64.expectedMemory Quic.CloseTimer.ARM64.throughCallMemory
    Quic.CloseTimer.ARM64.prefixMemory
  rw [timing.1, timing.2, conn, clock, mem, stack, saved.2.2.1, saved.2.2.2.1]
  unfold expectedMemory outcome reference
  have old' : ¬ 3 ≤ (s.mem.read64 (ptr s 0 + stateOffset)).toNat := old
  simp only [if_neg old, if_neg old']
  by_cases c : s.mem.read64 (ptr s 0#5 + reasonOffset) = 0#64
  all_goals
    have same : priorReason s = 0#64 ↔ s.mem.read64 (ptr s 0#5 + reasonOffset) = 0#64 := Iff.rfl
    cases h : (Quic.PTOPeriodUncapped.result (Quic.CloseTimer.ARM64.ptoInputs s)).2 <;>
      simp [c, same, h, timerScratch, scratchResult, prefixMemory, prefixStores, applyStores,
        connectionWrites, Quic.CloseTimer.reference, Quic.CloseTimer.ARM64.snapshot,
        Quic.CloseTimer.ARM64.closeOffset, Quic.CloseTimer.ARM64.lossOffset,
        Quic.CloseTimer.ARM64.pingOffset, flags, errorStores, reasonStores, Quic.CloseTimer.ARM64.ptoInputs]
  all_goals
    simp [Quic.CloseTimer.ARM64.ptoInputs] at h
    simp [c, h]

private theorem fetched_unique {program : Program} {s a b trace otherTrace}
    (first : Quic.CloseTimer.ARM64.Fetched program s trace a)
    (second : Quic.CloseTimer.ARM64.Fetched program s otherTrace b)
    (sameLength : trace.length = otherTrace.length) : a = b := by
  induction first generalizing b otherTrace with
  | done => cases second <;> simp_all
  | @next start mid instr tr alive fetch rest ih =>
    cases second with
    | done => simp at sameLength
    | @next _ _ instr' _ _ fetched tail =>
      have same : instr = instr' := Option.some.inj (fetch.symm.trans fetched)
      subst instr'
      exact ih tail (by simpa using sameLength)

theorem equal (base : Word) : WholeExpected base := by
  intro s ent
  obtain ⟨middle, front, saved, handoff⟩ := prefix_equal base s ent
  by_cases old : 3 ≤ (lifecycle s).toNat
  · rw [if_pos old] at handoff
    refine ⟨middle, middle, [], front, saved, by simp [old], saved, handoff.1, handoff.2.1, ?_, ?_⟩
    · simpa [expectedMemory, old] using handoff.2.2
    · simp [frontTrace, old]
  · rw [if_neg old] at handoff
    obtain ⟨pc, conn, clock, mem⟩ := handoff
    have entry := timerEntry ent saved pc conn clock mem
    obtain ⟨initial, resumed, final, prep, leaf, suffix, ret, sp, live, status, fp, lr, regs, amb, memory, steps⟩ :=
      Quic.CloseTimer.ARM64.equal (timerBase base) middle entry
    let trace := Quic.CloseTimer.ARM64.scheduleTrace (timerBase base) middle initial
    refine ⟨middle, final, trace, front, saved, ?_, ?_, ret.trans saved.2.2.2.1, status, ?_, ?_⟩
    · rw [if_neg old]
      obtain ⟨ready, args, proven⟩ := Quic.CloseTimer.ARM64.prepared_ready _ middle entry
      have unique := fetched_unique prep.history proven.history rfl
      have leafArgs : Quic.CloseTimer.ARM64.LeafArgs middle initial :=
        ⟨prep.inputs, unique ▸ args.1, unique ▸ args.2, prep.output⟩
      exact ⟨entry, conn, clock, mem, initial, resumed, leafArgs, prep, leaf, suffix, rfl⟩
    · exact ⟨sp.trans saved.1, live, fp.trans saved.2.2.1, lr.trans saved.2.2.2.1,
        fun r lo hi => (regs r lo hi).trans (saved.2.2.2.2.1 r lo hi), amb.trans saved.2.2.2.2.2⟩
    · exact memory.trans (composeMemory ent saved old conn clock mem)
    · have bound : (frontTrace base s).length ≤ 16 := by
        by_cases c : priorReason s = 0#64 <;> simp [frontTrace, old, c]
      change trace.length ≤ 59 at steps
      simp only [List.length_append]
      omega

end Quic.ConnClose.ARM64
