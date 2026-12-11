import Expected.QuicConnCloseX86_64Whole
import Proofs.QuicConnCloseX86_64
import Proofs.QuicCloseTimerX86_64Equal

namespace Quic.ConnClose.X86_64

open X86
open Quic.PTOPeriodUncapped (apart)
open Quic.PTOPeriodUncapped.X86_64 (address)
open Quic.CloseTimer.X86_64 (apartSymm subApart stableWord foldRead separateOffset)

private theorem finalStores (s : Cpu) (b : Word) (n : Nat)
    (h : apart b n s.regs.rdi Quic.PTOPeriodUncapped.connectionSize) :
    ∀ st ∈ prefixStores s, apart b n st.1 8 := by
  simpa [stores] using storeSep s h 15

private theorem preserveWord (m : Mem) (xs : List (Word × Word)) (a : Word)
    (sep : ∀ st ∈ xs, apart a 8 st.1 8) :
    (applyStores m xs).readSize .q a = m.readSize .q a := by
  induction xs generalizing m with
  | nil => rfl
  | cons head xs ih =>
    change (applyStores (m.writeSize .q head.1 head.2) xs).readSize .q a = _
    rw [ih _ (fun st mem => sep st (List.mem_cons_of_mem _ mem)), stableWord]
    exact sep head List.mem_cons_self

private theorem preserveImage (m : Mem) (xs : List (Word × Word)) (b : Word) (n : Nat)
    (sep : ∀ st ∈ xs, apart b n st.1 8) :
    (List.range n).map (fun i => UInt8.ofBitVec ((applyStores m xs).read (address b i))) =
      (List.range n).map (fun i => UInt8.ofBitVec (m.read (address b i))) := by
  apply List.map_congr_left
  intro i hi
  exact congrArg UInt8.ofBitVec (foldRead xs b n m sep i (List.mem_range.mp hi))

private theorem timerEntry (e : Entry base s r w x) (saved : Saved s t)
    (pc : t.rip = timerBase base) (conn : t.regs.rdi = s.regs.rdi)
    (clock : t.regs.rsi = s.regs.rsi) (sp : t.regs.rsp = s.regs.rsp)
    (df : t.flags.df = s.flags.df) (mem : t.mem = applyStores s.mem (prefixStores s)) :
    Quic.CloseTimer.X86_64.Entry (timerBase base) t r w x := by
  have ts := e.timer
  have sb : Quic.CloseTimer.X86_64.stackBase t = Quic.CloseTimer.X86_64.stackBase s :=
    congrArg (· - 48) sp
  have retSep : apart s.regs.rsp 8 s.regs.rdi Quic.PTOPeriodUncapped.connectionSize := by
    have h := subApart (apartSymm ts.connStack) (i := 48) (j := 0)
      (m := 8) (n := Quic.PTOPeriodUncapped.connectionSize) (by decide) (by omega)
    have lo := ts.stackLow
    have cancel : Quic.CloseTimer.X86_64.stackBase s + BitVec.ofNat 64 48 = s.regs.rsp := by
      unfold Quic.CloseTimer.X86_64.stackBase
      bv_omega
    change apart (Quic.CloseTimer.X86_64.stackBase s + BitVec.ofNat 64 48) 8
      (s.regs.rdi + BitVec.ofNat 64 0) Quic.PTOPeriodUncapped.connectionSize at h
    rw [cancel] at h
    simpa only [BitVec.add_zero] using h
  refine ⟨?_, ?_, saved.1, pc, ?_, ?_, ?_, df.trans ts.directionClear, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_, ?_, ts.ptoExtent, ts.ptoExecutable, ts.ptoCanonical, ts.codeExtent, ts.codeExecutable,
    ts.codeCanonical, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mem, Quic.CloseTimer.X86_64.memoryImage, preserveImage]
    · exact ts.image
    · exact finalStores s _ _ ts.codeConn
  · rw [mem, Quic.PTOPeriodUncapped.X86_64.memoryImage]
    have h := preserveImage s.mem (prefixStores s) (Quic.CloseTimer.X86_64.ptoBase (timerBase base))
      Quic.PTOPeriodUncapped.X86_64.byteImage.length (finalStores s _ _ ts.ptoConn)
    exact h.trans ts.ptoImage
  · simpa [sp] using ts.stackLow
  · simpa [sp] using ts.stackHigh
  · simpa [sp] using ts.stackAligned
  · simpa [conn] using ts.connExtent
  · simpa [clock] using ts.clockExtent
  · simpa [sb] using ts.stackCanonical
  · simpa [sb] using ts.stackReadable
  · simpa [sb] using ts.stackWritable
  · rw [mem, sp, preserveWord _ _ _ (finalStores s _ _ retSep)]
    exact ts.returnCanonical
  · simpa [clock] using ts.clockCanonical
  · simpa [clock] using ts.clockReadable
  · simpa [conn] using ts.connReadable
  · simpa [conn] using ts.connWritable
  · simpa [conn, clock] using ts.connClock
  · simpa [conn, sb] using ts.connStack
  · simpa [clock, sb] using ts.clockStack
  · simpa [conn] using ts.codeConn
  · simpa [sb] using ts.codeStack
  · simpa [conn] using ts.ptoConn
  · simpa [sb] using ts.ptoStack

theorem stackRead (e : Entry base s r w x) :
    (applyStores s.mem (prefixStores s)).readSize .q s.regs.rsp =
      s.mem.readSize .q s.regs.rsp := by
  apply preserveWord
  apply finalStores
  have h := subApart (apartSymm e.timer.connStack) (i := 48) (j := 0)
    (m := 8) (n := Quic.PTOPeriodUncapped.connectionSize) (by decide) (by omega)
  have cancel : Quic.CloseTimer.X86_64.stackBase s + BitVec.ofNat 64 48 = s.regs.rsp := by
    unfold Quic.CloseTimer.X86_64.stackBase
    bv_omega
  change apart (Quic.CloseTimer.X86_64.stackBase s + BitVec.ofNat 64 48) 8
    (s.regs.rdi + BitVec.ofNat 64 0) Quic.PTOPeriodUncapped.connectionSize at h
  rw [cancel] at h
  simpa only [BitVec.add_zero] using h

private theorem inputStable (s : Cpu) (i : Nat) (low : 96 ≤ i) (high : i + 8 ≤ 2^64) :
    (applyStores s.mem (prefixStores s)).readSize .q (s.regs.rdi + BitVec.ofNat 64 i) =
      s.mem.readSize .q (s.regs.rdi + BitVec.ofNat 64 i) := by
  have a (j : Nat) (sm : j + 8 ≤ i) :
      apart (s.regs.rdi + BitVec.ofNat 64 i) 8 (s.regs.rdi + BitVec.ofNat 64 j) 8 :=
    apartSymm (separateOffset _ sm high)
  apply preserveWord
  intro st member
  by_cases zero : priorReason s = 0#64
  · simp [prefixStores, errorStores, reasonStores, zero] at member
    rcases member with rfl | rfl | rfl | rfl
    · exact a 80 (by omega)
    · exact a 88 (by omega)
    · exact a 8 (by omega)
    · exact a 72 (by omega)
  · simp [prefixStores, errorStores, reasonStores, zero] at member
    rcases member with rfl | rfl | rfl
    · exact a 80 (by omega)
    · exact a 8 (by omega)
    · exact a 72 (by omega)

theorem stableTiming (e : Entry base s r w x)
    (conn : t.regs.rdi = s.regs.rdi) (clock : t.regs.rsi = s.regs.rsi)
    (mem : t.mem = applyStores s.mem (prefixStores s)) :
    Quic.CloseTimer.X86_64.ptoInputs t = Quic.CloseTimer.X86_64.ptoInputs s ∧
    Quic.CloseTimer.X86_64.snapshot t = Quic.CloseTimer.X86_64.snapshot s := by
  constructor
  · unfold Quic.CloseTimer.X86_64.ptoInputs
    rw [conn, mem]
    have rs : (applyStores s.mem (prefixStores s)).readSize .q (s.regs.rdi + Quic.PTOPeriodUncapped.smoothOffset)
        = s.mem.readSize .q (s.regs.rdi + Quic.PTOPeriodUncapped.smoothOffset) :=
      inputStable s _ (by decide) (by decide)
    have rv : (applyStores s.mem (prefixStores s)).readSize .q (s.regs.rdi + Quic.PTOPeriodUncapped.varianceOffset)
        = s.mem.readSize .q (s.regs.rdi + Quic.PTOPeriodUncapped.varianceOffset) :=
      inputStable s _ (by decide) (by decide)
    have rd : (applyStores s.mem (prefixStores s)).readSize .q (s.regs.rdi + Quic.PTOPeriodUncapped.delayOffset)
        = s.mem.readSize .q (s.regs.rdi + Quic.PTOPeriodUncapped.delayOffset) :=
      inputStable s _ (by decide) (by decide)
    rw [rs, rv, rd]
  · unfold Quic.CloseTimer.X86_64.snapshot
    rw [mem, clock]
    exact preserveWord _ _ _ (finalStores s _ _ (apartSymm e.timer.connClock))

private theorem composeMemory (e : Entry base s r w x)
    (old : ¬ 3 ≤ (lifecycle s).toNat)
    (conn : t.regs.rdi = s.regs.rdi) (clock : t.regs.rsi = s.regs.rsi)
    (sp : t.regs.rsp = s.regs.rsp) (mem : t.mem = applyStores s.mem (prefixStores s)) :
    Quic.CloseTimer.X86_64.expectedMemory (timerBase base) t = expectedMemory base s := by
  have timing := stableTiming e conn clock mem
  have sb : Quic.CloseTimer.X86_64.stackBase t = Quic.CloseTimer.X86_64.stackBase s :=
    congrArg (· - 48) sp
  unfold Quic.CloseTimer.X86_64.expectedMemory Quic.CloseTimer.X86_64.throughCallMemory
    Quic.CloseTimer.X86_64.preparedMemory Quic.CloseTimer.X86_64.prefixStores
  rw [timing.1, timing.2, conn, clock, mem, sb]
  unfold expectedMemory outcome reference
  have old' : ¬ 3 ≤ (s.mem.readSize .q (s.regs.rdi + stateOffset)).toNat := old
  simp only [if_neg old, if_neg old']
  by_cases zero : s.mem.readSize .q (s.regs.rdi + reasonOffset) = 0#64 <;>
    cases h : (Quic.PTOPeriodUncapped.result (Quic.CloseTimer.X86_64.ptoInputs s)).2 <;>
    simp [zero, priorReason, h, scratch, scratchResult, prefixStores, errorStores,
      reasonStores, applyStores, connectionWrites, Quic.CloseTimer.reference,
      Quic.CloseTimer.X86_64.snapshot, Quic.CloseTimer.X86_64.closeOffset,
      Quic.CloseTimer.X86_64.lossOffset, Quic.CloseTimer.X86_64.pingOffset, flags]
  all_goals rfl

private theorem fetched_unique {base : Word} {s a b trace otherTrace}
    (first : Quic.CloseTimer.X86_64.Fetched base s trace a)
    (second : Quic.CloseTimer.X86_64.Fetched base s otherTrace b)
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
  intro s r w x ent
  obtain ⟨middle, front, saved, handoff⟩ := prefix_equal base s r w x ent
  by_cases old : 3 ≤ (lifecycle s).toNat
  · rw [if_pos old] at handoff
    refine ⟨middle, middle, [], front, saved, by simp [old], saved,
      handoff.1, handoff.2.1, handoff.2.2.1, ?_, ?_⟩
    · simpa [expectedMemory, old] using handoff.2.2.2
    · simp [frontTrace, old]
  · rw [if_neg old] at handoff
    obtain ⟨pc, conn, clock, sp, df, mem⟩ := handoff
    have entry := timerEntry ent saved pc conn clock sp df mem
    obtain ⟨initial, resumed, final, prep, leaf, suffix, ret, finalSp, live, status, nv, amb, memory, steps⟩ :=
      Quic.CloseTimer.X86_64.equal (timerBase base) middle r w x entry
    let trace := Quic.CloseTimer.X86_64.scheduleTrace (timerBase base) middle initial
    have originalReturn : middle.mem.readSize .q middle.regs.rsp = s.mem.readSize .q s.regs.rsp := by
      rw [mem, sp]
      exact stackRead ent
    refine ⟨middle, final, trace, front, saved, ?_,
      ⟨live, nv.trans saved.2.1, amb.trans saved.2.2⟩, ret.trans originalReturn,
      status, finalSp.trans (congrArg (· + 8) sp), ?_, ?_⟩
    · rw [if_neg old]
      obtain ⟨ready, ran, _, connInput, space, period, stack, _, _, inputs, _, _, _⟩ :=
        Quic.CloseTimer.X86_64.prefix_ready (timerBase base) middle r w x entry
      have unique := fetched_unique prep ran rfl
      have leafArgs : Quic.CloseTimer.X86_64.LeafArgs middle initial :=
        ⟨unique ▸ inputs, unique ▸ connInput, unique ▸ space, unique ▸ period, unique ▸ stack⟩
      exact ⟨entry, conn, clock, sp, mem, initial, resumed, leafArgs, prep, leaf, suffix, rfl⟩
    · exact memory.trans (composeMemory ent old conn clock sp mem)
    · have bound : (frontTrace base s).length ≤ 13 := by
        by_cases zero : priorReason s = 0#64 <;> simp [frontTrace, old, zero]
      have tail : trace.length ≤ 59 := by
        simpa [trace, Quic.CloseTimer.X86_64.scheduleTrace] using steps
      simp only [List.length_append]
      omega

end Quic.ConnClose.X86_64
