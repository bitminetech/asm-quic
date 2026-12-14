import Expected.QuicConnCloseARM64Baseline
import Proofs.QuicConnCloseBaseline
import Proofs.QuicConnCloseARM64Equal
import Proofs.QuicCloseTimerARM64Baseline

namespace Quic.ConnClose.ARM64

open Arm64
open Quic.PTOPeriod.Linked (Profile)
open Quic.PTOPeriodUncapped.ARM64 (addr ptr ambient)
open Quic.CloseTimer.ARM64 (Event)

set_option linter.unusedSimpArgs false

private theorem replay (p : Profile) : Registered.Replay (model p) := by
  intro l s t a ran b u observed
  obtain ⟨i, x, pre, ha, path⟩ := ran.2.1
  obtain ⟨j, y, pre₂, hb, path₂⟩ := observed
  have start := Quic.CloseTimer.ARM64.localUnique pre pre₂ rfl
  subst j
  have pair : t = u ∧ y = x := by
    split at path <;> rename_i h <;> simp only [h, if_true, if_false] at path₂
    · exact ⟨path.1.trans path₂.1.symm, path₂.2.trans path.2.symm⟩
    · obtain ⟨m, n, _, begin₁, leaf, tail, tx⟩ := path
      obtain ⟨o, q, _, begin₂, leaf₂, tail₂, ty⟩ := path₂
      have atLeaf := Quic.CloseTimer.ARM64.localUnique begin₁.history begin₂.history rfl
      subst o
      have resumed := Quic.CloseTimer.ARM64.leafUnique leaf leaf₂ rfl
      subst q
      exact ⟨Quic.CloseTimer.ARM64.localUnique tail tail₂ rfl, ty.trans tx.symm⟩
  have same : b = a := by rw [hb, ha, pair.2]
  have stop := pair.1
  rw [same]
  subst u
  exact ⟨rfl, ran⟩

private theorem sameFront (s t : State) (same : publicView s = publicView t) :
    frontTrace s.pc s = frontTrace t.pc t := by
  have base : s.pc = t.pc := congrArg Registered.Public.base same
  have conn : ptr s 0 = ptr t 0 := congrArg (·.timer.conn) same
  have code : ptr s 2 = ptr t 2 := congrArg Registered.Public.error same
  have life : lifecycle s = lifecycle t := congrArg Registered.Public.lifecycle same
  have reason : ptr s 3 = ptr t 3 := congrArg Registered.Public.reason same
  have zero : (priorReason s = 0#64) ↔ (priorReason t = 0#64) :=
    by simpa [publicView] using congrArg Registered.Public.priorReasonZero same
  simp only [frontTrace, base, conn, code, reason, life, zero]

private theorem deterministic (p : Profile)
    (timer : Quic.Baseline.Equal (Quic.CloseTimer.Registered.requirements p
      (Quic.CloseTimer.ARM64.model p))) :
    Registered.sameTrace (model p) := by
  intro s t a b same left right
  obtain ⟨ta, ltrace, left⟩ := left
  obtain ⟨tb, rtrace, right⟩ := right
  have life : lifecycle s = lifecycle t := congrArg Registered.Public.lifecycle same
  have views : Quic.CloseTimer.ARM64.publicView (s.setPC (timerBase s.pc)) =
      Quic.CloseTimer.ARM64.publicView (t.setPC (timerBase t.pc)) :=
    congrArg Registered.Public.timer same
  rw [ltrace, rtrace, sameFront _ _ same]
  rw [← life] at right
  by_cases old : 3 ≤ (lifecycle s).toNat
  · rw [if_pos old] at left right
    rw [left, right]
  · rw [if_neg old] at left right
    rw [timer.priorContentsIndependent _ _ _ _ views left right]

private theorem frontBounded (p : Profile) (s : State) (e : Event) (mem : e ∈ frontTrace s.pc s) :
    Registered.BoundedAccess p (publicView s) e := by
  by_cases old : 3 ≤ (lifecycle s).toNat <;> by_cases close : priorReason s = 0#64 <;>
    simp [frontTrace, old, close] at mem
  all_goals
    repeat' rcases mem with rfl | mem
    all_goals
      first | contradiction | simp [Registered.BoundedAccess, Registered.candidateReads,
        Registered.candidateWrites, publicView, Quic.CloseTimer.ARM64.publicView, plain, State.setPC, ptr, State.readReg64, RegFile.read]

private theorem bounded (p : Profile)
    (timer : Quic.Baseline.Equal (Quic.CloseTimer.Registered.requirements p
      (Quic.CloseTimer.ARM64.model p))) :
    ∀ s trace, (model p).schedule s trace → ∀ e ∈ trace,
      Registered.BoundedAccess p ((model p).publicView s) e := by
  intro s trace scheduled e seen
  obtain ⟨tail, rfl, scheduled⟩ := scheduled
  rcases List.mem_append.mp seen with front | tailSeen
  · exact frontBounded p s e front
  · by_cases old : 3 ≤ (lifecycle s).toNat
    · rw [if_pos old] at scheduled
      simp [scheduled] at tailSeen
    · rw [if_neg old] at scheduled
      obtain ⟨inside, _⟩ := timer.memoryBounds _ _ scheduled e tailSeen
      exact ⟨fun r hr => List.mem_append_right _ (inside.1 r hr),
        fun w hw => List.mem_append_right _ (inside.2 w hw)⟩

private theorem transportSchedule (base : Word) (s m t : State) (ent : Entry base s)
    (sm : Saved s m) (me : Quic.CloseTimer.ARM64.Entry (timerBase base) m)
    (conn : ptr m 0 = ptr s 0) (clock : ptr m 1 = ptr s 1) (mem : m.mem = prefixMemory s)
    (trace : List Event) (history : TimerHistory (timerBase base) m trace t)
    (timer : Quic.Baseline.Equal (Quic.CloseTimer.Registered.requirements p
      (Quic.CloseTimer.ARM64.model p))) :
    Quic.CloseTimer.ARM64.schedule (s.setPC (timerBase s.pc)) trace := by
  let before := s.setPC (timerBase base)
  have timing := stableTiming ent conn clock mem
  have views : Quic.CloseTimer.ARM64.publicView m = Quic.CloseTimer.ARM64.publicView before := by
    change (⟨m.pc, ptr m 0, ptr m 1, m.sp, ptr m 30, Quic.CloseTimer.ARM64.snapshot m,
      Quic.CloseTimer.ARM64.ptoInputs m⟩ : Quic.CloseTimer.Registered.Public) =
      ⟨timerBase base, ptr s 0, ptr s 1, s.sp, ptr s 30, Quic.CloseTimer.ARM64.snapshot s,
        Quic.CloseTimer.ARM64.ptoInputs s⟩
    rw [me.pc, conn, clock, sm.1, sm.2.2.2.1, timing.1, timing.2]
  obtain ⟨i, r, args, _, _, _, scheduleEq⟩ := history
  have haveSchedule : Quic.CloseTimer.ARM64.schedule m trace :=
    ⟨i, args, by rwa [me.pc]⟩
  obtain ⟨j, inputs, prep⟩ := Quic.CloseTimer.ARM64.prepared_ready (timerBase base) before ent.timer
  let candidate := Quic.CloseTimer.ARM64.scheduleTrace (timerBase base) before j
  have preSchedule : Quic.CloseTimer.ARM64.schedule before candidate :=
    ⟨j, ⟨prep.inputs, inputs.1, inputs.2, prep.output⟩, rfl⟩
  have same := timer.priorContentsIndependent _ _ _ _ views haveSchedule preSchedule
  rw [ent.pc, same]
  exact preSchedule

private theorem baselineFor (p : Profile) (kind : p = .linuxArm ∨ p = .macosArm ∨ p = .windowsArm)
    (timer : Quic.Baseline.Equal (Quic.CloseTimer.Registered.requirements p
      (Quic.CloseTimer.ARM64.model p))) :
    Quic.Baseline.Equal (Registered.requirements p (model p)) := by
  refine Registered.baseline (model p) (replay p) ?_ ?_ (deterministic p timer) (bounded p timer) ?_ ?_ ?_
  · intro s
    change (outcome s.mem.read64 (ptr s 0) (ptr s 1) (ptr s 2) (ptr s 3)).1 = 0
    simp [outcome, reference, Quic.CloseTimer.reference]
    split <;> rfl
  · intro l s trace t entered run
    exact run.2.2.2.2.2
  · intro l s trace t entered run
    exact run.2.2.2.2.1.trans entered.2.1
  · intro l s trace t entered run
    exact ⟨run.2.2.2.1.2.1, run.2.2.2.1.2.2.2.2.2⟩
  · intro l s ent
    let b := l.base
    have timerSite : timerBase b = l.timer := by
      rcases kind with rfl | rfl | rfl <;> cases build : l.build <;>
        simp only [b, timerBase, Linked.Load.base, Linked.Load.timer, Linked.sites, Linked.standaloneSites, Linked.combinedSites, build] <;> bv_omega
    have callSite : l.timer + 32 = l.timerCall := by
      rcases kind with rfl | rfl | rfl <;> cases build : l.build <;>
        simp only [Linked.Load.timer, Linked.Load.timerCall, Linked.sites, Linked.standaloneSites, Linked.combinedSites, build] <;> bv_omega
    have ptoSite : Quic.CloseTimer.ARM64.ptoBase l.timer = l.pto := by
      rcases kind with rfl | rfl | rfl <;> cases build : l.build <;>
        simp only [Quic.CloseTimer.ARM64.ptoBase, Linked.Load.timer, Linked.Load.pto, Linked.sites, Linked.standaloneSites, Linked.combinedSites, build] <;> bv_omega
    have bound : Registered.steps p = 75 := by rcases kind with rfl | rfl | rfl <;> rfl
    obtain ⟨middle, t, tail, front, savedMid, next, saved, pc, status, mem, len⟩ := equal b s ent.1
    let trace := frontTrace b s ++ tail
    refine ⟨trace, t, ⟨?_, ?_, mem, saved, pc, status⟩,
      ⟨timerSite, callSite, ptoSite, middle, tail, front, rfl, ?_⟩, ?_⟩
    · refine ⟨tail, by rw [ent.1.pc], ?_⟩
      by_cases old : 3 ≤ (lifecycle s).toNat
      · rw [if_pos old] at next ⊢
        exact next.2
      · rw [if_neg old] at next ⊢
        exact transportSchedule b s middle t ent.1 savedMid next.1 next.2.1 next.2.2.1
          next.2.2.2.1 tail next.2.2.2.2 timer
    · refine ⟨middle, tail, front, rfl, ?_⟩
      by_cases old : 3 ≤ (lifecycle s).toNat
      · rw [if_pos old] at next ⊢
        exact next
      · rw [if_neg old] at next ⊢
        rw [← timerSite]
        exact next.2.2.2.2
    · by_cases old : 3 ≤ (lifecycle s).toNat
      · rw [if_pos old] at next ⊢
        exact next
      · rw [if_neg old] at next ⊢
        rw [← timerSite]
        exact ⟨next.1, next.2.1, next.2.2.1, savedMid.2.2.2.1.trans ent.2.1, next.2.2.2.2⟩
    · rwa [bound]

theorem linux_baseline_equal : LinuxBaseline :=
  baselineFor _ (by simp) Quic.CloseTimer.ARM64.linux_baseline_equal

theorem macos_baseline_equal : MacosBaseline :=
  baselineFor _ (by simp) Quic.CloseTimer.ARM64.macos_baseline_equal

theorem windows_baseline_equal : WindowsBaseline :=
  baselineFor _ (by simp) Quic.CloseTimer.ARM64.windows_baseline_equal

end Quic.ConnClose.ARM64
