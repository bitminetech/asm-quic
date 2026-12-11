import Expected.QuicPTOPeriodUncappedRISCV64Equal
import Proofs.QuicPTOPeriodUncappedLinked
import Proofs.QuicPTOPeriodUncappedReference
import Proofs.QuicPTOPeriodUncappedRISCV64Invalid
import Proofs.QuicPTOPeriodUncappedRISCV64Variance
import Proofs.QuicPTOPeriodUncappedRISCV64Remaining
import Proofs.RISCV64StableRAM

noncomputable section
namespace Quic.PTOPeriodUncapped.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1 Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM

set_option maxRecDepth 100000
set_option maxHeartbeats 60000000

private theorem executorExtends {s t : RAMMachine} {i : instruction}
    (h : (executeSite i).run s = .ok (.Retire_Success ()) t) :
    (executeFull i).run s = .ok (.Retire_Success ()) t := by
  cases i <;> first | exact h | cases h

private theorem retireExtends {s t : RAMMachine} (width : Nat) (i : instruction)
    (h : (retireDecoded executeSite width i).run s = .ok true t) :
    (retireDecoded executeFull width i).run s = .ok true t := by
  unfold retireDecoded at *
  simp only [run_bind] at *
  split at h
  next pc prior eq =>
    try rw [eq]
    split at h
    next cleared after stage =>
      try rw [stage]
      split at h
      next result executed got =>
        cases result <;> simp only [run_pure] at h
        case Retire_Success u =>
          cases u
          rw [executorExtends got]
          exact h
        all_goals cases h
      next f m => cases h
    next f m => cases h
  next f m => cases h

private theorem fetchExtends {s t : RAMMachine}
    (h : (retireFetched executeSite).run s = .ok true t) :
    (retireFetched executeFull).run s = .ok true t := by
  unfold retireFetched at *
  simp only [run_bind] at *
  split at h
  next result state eq =>
    try rw [eq]
    cases result <;> simp only [run_pure, run_bind] at *
    case F_RVC word =>
      split at h
      next inst u decoded =>
        try rw [decoded]
        exact retireExtends 2 _ h
      · cases h
    case F_Base word =>
      split at h
      next inst u decoded =>
        try rw [decoded]
        exact retireExtends 4 _ h
      · cases h
    all_goals cases h
  next f m => cases h

private theorem observeExtends (c : Context) (s : RAMMachine) (event : Event)
    (h : observeAt c.p.base s = some event) (mem : event ∈ expectedTrace c) :
    observeFull c.p.base s = some event := by
  have observedPC : s.regs.get? .PC = some event.1 := by
    unfold observeAt at h
    cases get : s.regs.get? .PC with
    | none => simp [get] at h
    | some pc =>
      simp only [get, bind, Option.bind] at h
      split at h
      · cases src : s.regs.get? .x11 <;> simp [src, pure] at h
        exact congrArg (fun e : Event => some e.1) h
      · have eq := Option.some.inj h
        exact congrArg (fun e : Event => some e.1) eq
  have delta (n : Nat) : ((relativeAddress c.p.base n) - c.p.base).toNat = n % 2^64 := by
    rw [relativeAddress, BitVec.add_comm, BitVec.add_sub_cancel]
    exact BitVec.toNat_ofNat _ _
  have same : observeFull c.p.base s = observeAt c.p.base s := by
    simp only [observeFull, observeAt, observedPC, bind, Option.bind]
    simp only [expectedTrace, List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with e | e | e | e | e
    all_goals
      rw [e]
      simp only [delta]
      rfl
  exact same.trans h

private theorem invalidToFull (c : Context) {s t : RAMMachine} {trace : List Event}
    (h : Fetched c.p.base s trace t) (contained : ∀ e ∈ trace, e ∈ expectedTrace c) :
    FetchedFull c.p.base s trace t := by
  induction h with
  | done => exact .done _
  | next obs step _ ih =>
    exact .next (observeExtends c _ _ obs (contained _ (by simp))) (fetchExtends step)
      (ih (fun e he => contained e (List.mem_cons_of_mem _ he)))

theorem equal : CoreExpected := by
  intro c out
  by_cases unknown : 2 < (inputs c.toContext).space.toNat
  · obtain ⟨t, fetched, mem, norm⟩ := invalid_space_equal c.toContext unknown
    have result : Quic.PTOPeriodUncapped.result (inputs c.toContext) = (2, none) := by
      rw [← checkedPeriod_eq]
      unfold checkedPeriod
      rw [if_pos (Or.inl unknown)]
    refine ⟨t, ?_, ?_, ?_, ?_⟩
    · simpa only [fullTrace, if_pos unknown] using invalidToFull c.toContext fetched (fun _ h => h)
    · simpa only [storeReference, result] using mem
    · refine ⟨norm.1, norm.2.1, ?_⟩
      intro reg keep
      exact norm.2.2 reg keep.1 keep.2.1 keep.2.2.1 keep.2.2.2.1 keep.2.2.2.2.1
    · simp [fullTrace, unknown, expectedTrace]
  · have valid : (inputs c.toContext).space.toNat ≤ 2 := by omega
    by_cases variance : (inputs c.toContext).variance >>> (62 : Nat) ≠ 0
    · obtain ⟨t, fetched, mem, norm, bound⟩ := variance_overflow_equal c valid variance
      have outcome : result (inputs c.toContext) = (2, none) := by
        rw [← checkedPeriod_eq]
        unfold checkedPeriod
        rw [if_pos (Or.inr variance)]
      refine ⟨t, ?_, ?_, norm, ?_⟩
      · simpa only [fullTrace, if_neg unknown, if_pos variance] using fetched
      · simpa only [storeReference, outcome] using mem
      · rw [fullTrace, if_neg unknown, if_pos variance, bound]
        decide
    · obtain ⟨t, fetched, mem, norm, bound⟩ := remaining_equal c out valid (Classical.not_not.mp variance)
      have trace : fullTrace c = remainingTrace c := by simp only [fullTrace, if_neg unknown, if_neg variance]
      exact ⟨t, trace.symm ▸ fetched, mem, norm, trace.symm ▸ bound⟩

theorem linux_equal : LinuxExpected := by
  refine ⟨Linked.load_preserved .linuxRV, ?_⟩
  intro call c out _ returns
  obtain ⟨t, trace, mem, norm, bound⟩ := equal c out
  exact ⟨t, trace, mem, norm, congrArg some returns ▸ norm.1, bound⟩

theorem public_trace (c other : FullContext)
    (values : inputs c.toContext = inputs other.toContext) (base : c.p.base = other.p.base)
    (conn : c.p.conn = other.p.conn) (space : c.p.spacePtr = other.p.spacePtr) (out : c.p.outPtr = other.p.outPtr) :
    fullTrace c = fullTrace other := by
  simp only [fullTrace, expectedTrace, varianceTrace, remainingTrace, firstTrace, floorTrace,
    smoothTrace, failTrace, pureEvent, smoothSum, delaySum, routeTrace, delayTrace, countTrace,
    shiftTrace, successTrace, outputPeriod, values]
  change c.toContext.p.base = other.toContext.p.base at base
  change c.toContext.p.conn = other.toContext.p.conn at conn
  change c.toContext.p.spacePtr = other.toContext.p.spacePtr at space
  change c.toContext.p.outPtr = other.toContext.p.outPtr at out
  have events : pureEvent c = pureEvent other := by
    funext i
    unfold pureEvent
    rw [base]
  rw [base, conn, space, out, events]

theorem trace_access (c : FullContext) :
    ∀ e ∈ fullTrace c, permittedAccess ⟨c.p.conn, c.p.spacePtr, c.p.outPtr⟩ e := by
  unfold fullTrace
  split
  · simp [expectedTrace, permittedAccess]
  split
  · simp [varianceTrace, permittedAccess]
  unfold remainingTrace floorTrace
  split
  all_goals
    split
    · simp [firstTrace, smoothTrace, failTrace, pureEvent, permittedAccess]
    split
    · simp [firstTrace, smoothTrace, routeTrace, delayTrace, failTrace, pureEvent, permittedAccess]
    unfold countTrace
    split <;> split <;> (try split) <;>
      simp [firstTrace, smoothTrace, routeTrace, delayTrace, shiftTrace, successTrace,
        failTrace, pureEvent, permittedAccess]

end Quic.PTOPeriodUncapped.RISCV64
