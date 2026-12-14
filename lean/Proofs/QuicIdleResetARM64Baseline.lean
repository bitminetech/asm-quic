import Expected.QuicIdleResetARM64Baseline
import Proofs.QuicIdleResetBaseline
import Proofs.QuicIdleResetARM64Core

namespace Quic.IdleReset.ARM64

open Arm64
open Quic.PTOPeriodUncapped.Linked (Profile)
open Quic.PTOPeriodUncapped.ARM64 (addr ptr)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 5000
set_option maxHeartbeats 5000000

private theorem localUnique {base : Program} {s t u : State} {a b}
    (x : Fetched base s a t) (y : Fetched base s b u) (len : a.length = b.length) : t = u := by
  induction x generalizing b u with
  | done => cases y <;> simp_all
  | next live step frame _ ih =>
    cases y with
    | done => simp at len
    | next live₂ step₂ frame₂ rest =>
      have eq := step.symm.trans step₂
      injection eq
      subst_vars
      exact ih rest (Nat.succ.inj len)

private theorem leafUnique {base : Program} {s t u : State} {a b}
    (x : Quic.PTOPeriodUncapped.ARM64.Fetched base s a t) (y : Quic.PTOPeriodUncapped.ARM64.Fetched base s b u) (len : a.length = b.length) : t = u := by
  induction x generalizing b u with
  | done => cases y <;> simp_all
  | next live step _ ih =>
    cases y with
    | done => simp at len
    | next live₂ step₂ rest =>
      have eq := step.symm.trans step₂
      injection eq
      subst_vars
      exact ih rest (Nat.succ.inj len)

private theorem replay (p : Quic.PTOPeriodUncapped.Linked.Profile) : Registered.Replay (model p) := by
  intro s t a ran b u observed len
  have first := ran.2.1
  obtain ⟨i, pre, tail, path⟩ := first
  obtain ⟨j, pre₂, tail₂, path₂⟩ := observed
  have pair : i = j ∧ b = a := by
    by_cases h : waitWord s = 0
    · simp only [InitialTrace, h, if_true] at pre pre₂ path path₂
      exact ⟨localUnique pre pre₂ rfl, path₂.trans path.symm⟩
    · simp only [h, if_false] at path path₂
      obtain ⟨k, l, front, leaf, _, back, ha⟩ := path
      obtain ⟨m, n, front₂, leaf₂, _, back₂, hb⟩ := path₂
      have start := localUnique front.1 front₂.1 rfl
      subst m
      have middle := leafUnique leaf leaf₂ rfl
      subst n
      exact ⟨localUnique back back₂ rfl, hb.trans ha.symm⟩
  obtain ⟨rfl, same⟩ := pair
  have stop := localUnique tail tail₂ rfl
  subst u
  rw [same]
  exact ⟨rfl, ran⟩

private theorem publicSchedule (p : Profile) : Registered.sameTrace (model p) := by
  intro s t a b eq sa sb
  have base : s.pc = t.pc := congrArg Registered.Public.base eq
  have conn : ptr s 0 = ptr t 0 := congrArg Registered.Public.conn eq
  have clock : ptr s 1 = ptr t 1 := congrArg Registered.Public.clock eq
  have keep : ptr s 2 = ptr t 2 := congrArg Registered.Public.keep eq
  have stack : s.sp = t.sp := congrArg Registered.Public.stack eq
  have words : inputs s = inputs t := congrArg Registered.Public.values eq
  have fr : frameBase s = frameBase t := congrArg (· - 64) stack
  have wait : waitWord s = waitWord t := by unfold waitWord; rw [words]
  change schedule s a at sa
  change schedule t b at sb
  by_cases disable : waitWord t = (0 : Word)
  · rw [schedule, wait, if_pos disable] at sa
    rw [schedule, if_pos disable] at sb
    rw [sa, sb]
    simp only [disabledTrace, localTrace, saveTrace, selectionTrace, tailTrace, base, conn, clock, keep, fr, words]
  · rw [schedule, wait, if_neg disable] at sa
    rw [schedule, if_neg disable] at sb
    obtain ⟨i, ⟨iv, ic, ia, io⟩, ha⟩ := sa
    obtain ⟨j, ⟨jv, jc, ja, jo⟩, hb⟩ := sb
    have leaf := Quic.PTOPeriodUncapped.ARM64.public_trace (ptoBase t.pc) i j
      (iv.trans ((congrArg ptoInputs words).trans jv.symm)) (ic.trans (conn.trans jc.symm))
      (ia.trans ((congrArg (· + 48) fr).trans ja.symm))
      (io.trans ((congrArg (· + 56) fr).trans jo.symm))
    rw [ha, hb]
    simp only [checkedTrace, localTrace, saveTrace, selectionTrace, tailTrace, callTrace,
      ptoResult, base, conn, clock, keep, fr, words, wait, leaf]

private theorem allPlain (base : Word) (l : List Nat) {a : Registered.Public} {p : Profile} :
    ∀ e ∈ l.map (plain base), Registered.BoundedAccess p a e := by
  intro e h
  obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
  simp [Registered.BoundedAccess, plain]

private theorem bounded (p : Profile)
    (kind : p = .linuxArm ∨ p = .macosArm ∨ p = .windowsArm) :
    ∀ s trace, (model p).schedule s trace → ∀ e ∈ trace,
      Registered.BoundedAccess p ((model p).publicView s) e := by
  intro s trace sched
  let base := s.pc
  let a := publicView s
  let f := frameBase s
  let clock := ptr s 1
  let conn := ptr s 0
  let keep := ptr s 2
  let i := inputs s
  have stackR : Registered.stackReads p a =
      [(f,16), (f+16,8), (f+24,8), (f+32,8), (f+40,8), (f+48,8), (f+56,8)] := by
    rcases kind with rfl|rfl|rfl <;> rfl
  have stackW : Registered.stackWrites p a =
      [(f,16), (f+16,16), (f+32,8), (f+40,16), (f+56,8)] := by
    rcases kind with rfl|rfl|rfl <;> rfl
  have timerR : Registered.timerReads a =
      [(clock,8), (keep,8), (conn+localOffset,8), (conn+peerOffset,8),
       (conn+Quic.PTOPeriodUncapped.smoothOffset,8), (conn+Quic.PTOPeriodUncapped.varianceOffset,8),
       (conn+Quic.PTOPeriodUncapped.delayOffset,8), (conn+Quic.PTOPeriodUncapped.countOffset,8)] := rfl
  have timerW : Registered.timerWrites a = [(conn+idleOffset,8), (conn+pingOffset,8)] := rfl
  let safe := fun evt => Registered.BoundedAccess p a evt
  have combo {x y : List Event} (hx : ∀ e ∈ x, safe e) (hy : ∀ e ∈ y, safe e) :
      ∀ e ∈ x ++ y, safe e :=
    fun e h => (List.mem_append.mp h).elim (hx e) (hy e)
  have front : ∀ e ∈ localTrace base s, safe e := by
    apply combo _ (allPlain _ _)
    intro e h
    simp only [saveTrace, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [safe, Registered.BoundedAccess, stackR, stackW, timerR, timerW, plain, f, conn]
  have nestedHead : ∀ e ∈ callTrace base s, safe e := by
    intro e h
    simp only [callTrace, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [safe, Registered.BoundedAccess, stackR, stackW, timerR, timerW, plain, f, conn]
  have active : ∀ e ∈ activeOffsets base f clock (waitWord s) i.clockUs (ptoResult s), safe e := by
    intro e h
    unfold activeOffsets at h
    cases hp : ptoResult s with
    | none =>
      simp only [hp, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl|rfl|rfl <;> simp [safe, Registered.BoundedAccess, plain]
    | some w =>
      simp only [hp, List.cons_append, List.nil_append, List.mem_cons] at h
      rcases h with rfl|rfl|rfl|rfl|rfl|h <;>
        try simp [safe, Registered.BoundedAccess, stackR, stackW, timerR, timerW, plain]
      split at h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl|rfl <;> simp [safe, Registered.BoundedAccess, plain]
      · simp only [List.cons_append, List.nil_append, List.mem_cons] at h
        rcases h with rfl|rfl|h <;> try simp [safe, Registered.BoundedAccess, plain]
        split at h
        · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
          rcases h with rfl|rfl <;> simp [safe, Registered.BoundedAccess, plain]
        · simp only [List.cons_append, List.nil_append, List.mem_cons] at h
          rcases h with rfl|rfl|rfl|rfl|h <;>
            try solve | simp [safe, Registered.BoundedAccess, stackR, stackW, timerR, timerW, plain]
          simpa [Registered.BoundedAccess, stackR, stackW, timerR, timerW] using allPlain base _ (p := p) (a := a) _ h
  have tail : ∀ e ∈ tailTrace base s, safe e := by
    apply combo (combo _ _) _
    · intro e h
      simp only [idleStoreTrace, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl|rfl|rfl|rfl <;>
        simp [safe, Registered.BoundedAccess, stackR, stackW, timerR, timerW, f, conn, keep]
    · intro e h
      unfold pingOffsets at h
      simp only [List.mem_cons] at h
      rcases h with rfl|h
      · simp [safe, Registered.BoundedAccess, plain]
      · split at h
        · simp only [List.mem_singleton] at h
          subst e
          simp [safe, Registered.BoundedAccess, plain]
        · simp only [List.mem_append] at h
          rcases h with h|h
          · exact allPlain _ _ _ h
          · split at h
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl|rfl <;> simp [safe, Registered.BoundedAccess, plain]
            · simp only [List.cons_append, List.nil_append, List.mem_cons] at h
              rcases h with rfl|rfl|rfl|rfl|h
              all_goals first | exact allPlain _ _ e h |
                simp [safe, Registered.BoundedAccess, stackR, stackW, timerR, timerW, plain, f, clock]
    · intro e h
      simp only [finishTrace, List.mem_cons, List.not_mem_nil, or_false] at h
      rcases h with rfl|rfl|rfl|rfl <;>
        simp [safe, Registered.BoundedAccess, stackR, stackW, timerR, timerW, plain, f, conn]
  change schedule s trace at sched
  unfold schedule at sched
  split at sched
  · rw [sched]
    exact combo (combo front (allPlain base [21,44])) tail
  · obtain ⟨initial, ⟨_, c, space, out⟩, h⟩ := sched
    rw [h]
    have leaf : ∀ e ∈ (Quic.PTOPeriodUncapped.ARM64.fullTrace (ptoBase base) initial).map Registered.embed,
        safe e := by
      intro e he
      obtain ⟨evt, member, rfl⟩ := List.mem_map.mp he
      exact Registered.pto_access _ evt (Quic.PTOPeriodUncapped.ARM64.trace_access _ initial evt member) c
        (by change (ptr initial 1, 8) ∈ Registered.stackReads p a; rw [space, stackR]; simp [f])
        (by change (ptr initial 2, 8) ∈ Registered.stackWrites p a; rw [out, stackW]; simp [f])
    exact combo (combo (combo (combo front nestedHead) leaf) active) tail

private theorem deadlineBound (base : Nat) (x y : Word) : (deadlineOffsets base x y).length ≤ 6 := by
  unfold deadlineOffsets
  split
  · change 4 ≤ 6; decide
  · split
    · change 6 ≤ 6; decide
    · change 4 ≤ 6; decide

private theorem activeBound (base f clock idle now : Word) (pto : Option Word) :
    (activeOffsets base f clock idle now pto).length ≤ 19 := by
  cases pto with
  | none => change 3 ≤ 19; decide
  | some p =>
    by_cases c2 : (p+p).toNat < p.toNat
    · simp only [activeOffsets, if_pos c2, List.length_append, List.length_cons, List.length_nil]
      decide
    · by_cases c3 : (p+p+p).toNat < p.toNat
      · simp only [activeOffsets, if_neg c2, if_pos c3,
          List.length_append, List.length_cons, List.length_nil]
        decide
      · simp only [activeOffsets, if_neg c2, if_neg c3,
          List.length_append, List.length_cons, List.length_nil, List.length_map]
        have h := deadlineBound 38 (idealMax idle (p+p+p)) now
        omega

private theorem pingBound (base f clock ms now : Word) :
    (pingOffsets base f clock ms now).length ≤ 17 := by
  unfold pingOffsets
  split
  · change 2 ≤ 17; decide
  · split
    · change 9 ≤ 17; decide
    · simp only [List.length_cons, List.length_append, List.length_nil, List.length_map]
      have h := deadlineBound 60 (ms*1000) now
      omega

private theorem tailBound (base : Word) (s : State) : (tailTrace base s).length ≤ 25 := by
  have h := pingBound base (frameBase s) (ptr s 1) (inputs s).keepAliveMs (inputs s).clockUs
  simp only [tailTrace, idleStoreTrace, finishTrace, List.length_append, List.length_cons, List.length_nil]
  omega

private theorem localBound (base : Word) (s : State) : (localTrace base s).length ≤ 21 := by
  simp only [localTrace, saveTrace, selectionTrace, List.length_map, List.length_append, List.length_cons,
    List.length_nil, convertOffsets, chooseOffsets]
  split <;> split <;> decide

private theorem leafBound (base : Word) (s : State) (e : Quic.PTOPeriodUncapped.ARM64.Entry base s) :
    (Quic.PTOPeriodUncapped.ARM64.fullTrace base s).length ≤ 29 := by
  obtain ⟨_, _, _, _, bound⟩ := Quic.PTOPeriodUncapped.ARM64.equal base s e
  exact bound

private theorem baselineFor (p : Profile)
    (kind : p = .linuxArm ∨ p = .macosArm ∨ p = .windowsArm) :
    Quic.Baseline.Equal (Registered.requirements p (model p)) := by
  refine Registered.baseline (model p) (replay p) ?_ (publicSchedule p) (bounded p kind) ?_ ?_ ?_
  · intro l s trace t ent run
    exact run.2.2.2.2.2.2.1
  · intro l s trace t ent run
    exact run.2.2.2.1.trans ent.2.1
  · intro l s trace t ent run
    exact ⟨run.2.2.2.2.1, run.2.2.2.2.2.2.2.2.2.1⟩
  · intro l s ent
    let base := l.base
    have e := ent.1
    have linkedPTO : ptoBase base = l.pto := by
      rcases kind with rfl | rfl | rfl <;> simp only [base, Registered.Load.base,
        Registered.Load.pto, Linked.ptoDistance, ptoBase] <;> bv_omega
    have linkedRet : resume base = l.continuation := by
      rcases kind with rfl | rfl | rfl <;> rfl
    obtain ⟨u, t, pre, tail, mem, abi⟩ := core base s e
    have frontCount := localBound base s
    have tailCount := tailBound base s
    have postCount := activeBound base (frameBase s) (ptr s 1) (waitWord s) (inputs s).clockUs (ptoResult s)
    by_cases disabled : waitWord s = (0 : Word)
    · let trace := disabledTrace base s
      refine ⟨trace, t, ⟨?_, ?_, mem, abi⟩, ⟨linkedPTO, linkedRet, ?_⟩, ?_⟩
      · change schedule s trace
        rw [schedule, if_pos disabled, e.pc]
      · change fetched s trace t
        unfold fetched
        rw [e.pc]
        refine ⟨u, pre, tail, ?_⟩
        rw [if_pos disabled]
      · rw [if_pos disabled]
      · change trace.length ≤ 110
        simp only [trace, disabledTrace, List.length_append, List.length_cons, List.length_nil]
        omega
    · have splitPath := pre
      rw [InitialTrace, if_neg disabled] at splitPath
      obtain ⟨initial, returned, prep, leaf, back, _, run⟩ := splitPath
      have args : LeafArgs s initial := ⟨prep.2.2.1, prep.2.2.2.2.1,
        prep.2.2.2.2.2.1, prep.2.2.2.2.2.2.1⟩
      have traceCount := leafBound (ptoBase base) initial prep.2.1
      let trace := checkedTrace base s initial
      refine ⟨trace, t, ⟨?_, ?_, mem, abi⟩, ⟨linkedPTO, linkedRet, ?_⟩, ?_⟩
      · change schedule s trace
        rw [schedule, if_neg disabled, e.pc]
        exact ⟨initial, args, rfl⟩
      · change fetched s trace t
        unfold fetched
        rw [e.pc]
        refine ⟨u, pre, tail, ?_⟩
        rw [if_neg disabled]
        exact ⟨initial, returned, prep, leaf, back, run, rfl⟩
      · rw [if_neg disabled]
        exact ⟨initial, returned, u, args, prep, prep.2.2.2.2.2.2.2.2.2.1.trans linkedRet,
          back.trans linkedRet, linkedPTO ▸ leaf, run, tail, rfl⟩
      · change trace.length ≤ 110
        simp only [trace, checkedTrace, callTrace, List.length_append, List.length_cons, List.length_nil,
          List.length_map]
        omega

theorem linux_baseline_equal : LinuxBaseline := baselineFor _ (Or.inl rfl)
theorem macos_baseline_equal : MacosBaseline := baselineFor _ (Or.inr (Or.inl rfl))
theorem windows_baseline_equal : WindowsBaseline := baselineFor _ (Or.inr (Or.inr rfl))

theorem linux_image : imageBytes = Linked.byteImage .linuxArm := by decide +kernel
theorem macos_image : imageBytes = Linked.byteImage .macosArm := by decide +kernel
theorem windows_image : imageBytes = Linked.byteImage .windowsArm := by decide +kernel

end Quic.IdleReset.ARM64
