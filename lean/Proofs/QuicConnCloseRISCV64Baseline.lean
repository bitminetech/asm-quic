import Expected.QuicConnCloseRISCV64Baseline
import Proofs.QuicConnCloseBaseline
import Proofs.QuicConnCloseRISCV64Equal
import Proofs.QuicCloseTimerRISCV64Baseline

noncomputable section
namespace Quic.ConnClose.RISCV64

open LeanRV64D Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.PTOPeriodUncapped.RISCV64 (relativeAddress)
open Quic.CloseTimer.RISCV64 (view)

set_option linter.unusedSimpArgs false

private theorem sameFront (s t : State) (same : publicView s = publicView t) : front s = front t := by
  have base : s.call.base = t.call.base := congrArg Registered.Public.base same
  have conn : s.call.timer.conn = t.call.timer.conn := congrArg (·.timer.conn) same
  have error : s.call.error = t.call.error := congrArg Registered.Public.error same
  have life : lifecycle s.placement s.call = lifecycle t.placement t.call :=
    congrArg Registered.Public.lifecycle same
  have reason : s.call.reason = t.call.reason := congrArg Registered.Public.reason same
  have zero : (priorReason s.placement s.call = 0) ↔ (priorReason t.placement t.call = 0) :=
    by simpa [publicView] using congrArg Registered.Public.priorReasonZero same
  simp only [front, frontTrace, plain, base, conn, error, reason, life, zero]

private theorem deterministic : Registered.sameTrace model := by
  intro s t a b same left right
  obtain ⟨ta, ltrace, left⟩ := left
  obtain ⟨tb, rtrace, right⟩ := right
  have life : lifecycle s.placement s.call = lifecycle t.placement t.call :=
    congrArg Registered.Public.lifecycle same
  have views : Quic.CloseTimer.RISCV64.publicView (timerState s.placement s.call.timer) =
      Quic.CloseTimer.RISCV64.publicView (timerState t.placement t.call.timer) :=
    congrArg Registered.Public.timer same
  have timer := Quic.CloseTimer.RISCV64.linux_baseline_equal
  rw [ltrace, rtrace, sameFront _ _ same]
  rw [← life] at right
  by_cases old : 3 ≤ (lifecycle s.placement s.call).toNat
  · rw [if_pos old] at left right
    rw [left, right]
  · rw [if_neg old] at left right
    rw [timer.priorContentsIndependent _ _ _ _ views left right]

private theorem frontBounded (s : State) (e : Registered.Event) (seen : e ∈ front s) :
    Registered.BoundedAccess .linuxRV (publicView s) e := by
  by_cases old : 3 ≤ (lifecycle s.placement s.call).toNat <;>
    by_cases zero : priorReason s.placement s.call = 0#64 <;>
    simp [front, frontTrace, old, zero] at seen
  all_goals
    repeat' rcases seen with rfl | seen
    all_goals
      first | contradiction | simp [Registered.BoundedAccess, Registered.embed, Registered.candidateReads,
        Registered.candidateWrites, publicView, Quic.CloseTimer.RISCV64.publicView, timerState, plain]

private theorem bounded :
    ∀ s trace, model.schedule s trace → ∀ e ∈ trace,
      Registered.BoundedAccess .linuxRV (model.publicView s) e := by
  intro s trace scheduled e seen
  obtain ⟨tail, rfl, scheduled⟩ := scheduled
  rcases List.mem_append.mp seen with first | last
  · exact frontBounded s e first
  · by_cases old : 3 ≤ (lifecycle s.placement s.call).toNat
    · rw [if_pos old] at scheduled
      simp [scheduled] at last
    · rw [if_neg old] at scheduled
      obtain ⟨inside, _⟩ := Quic.CloseTimer.RISCV64.linux_baseline_equal.memoryBounds _ _ scheduled e last
      exact ⟨fun r hr => List.mem_append_right _ (inside.1 r hr),
        fun w hw => List.mem_append_right _ (inside.2 w hw)⟩

private theorem transportSchedule (e : Entry p c) (frame : FrontFrame p c m)
    (history : TimerHistory p (timerAt c m) trace t) :
    Quic.CloseTimer.RISCV64.schedule (timerState p c.timer) trace := by
  obtain ⟨ctx, _, _, args, _, _, _, _, same⟩ := history
  have timing := stableTiming e frame
  refine ⟨ctx, ⟨args.1.trans timing.1, args.2⟩, same.trans ?_⟩
  have post : Quic.CloseTimer.RISCV64.postPeriod p (timerAt c m) = Quic.CloseTimer.RISCV64.postPeriod p c.timer :=
    congrArg (fun inputs => (Quic.PTOPeriodUncapped.result inputs).2) timing.1
  simp only [Quic.CloseTimer.RISCV64.scheduleTrace, timerState, Quic.CloseTimer.RISCV64.suffixTrace, post, timing.2]
  rfl

theorem linux_baseline_equal : LinuxBaseline := by
  refine Registered.baseline model ?_ ?_ deterministic bounded ?_ ?_ ?_
  · intro s
    change (outcome (fun a => mappedBytes (view s.placement s.call.timer.initial) a 8)
      s.call.timer.conn s.call.timer.clock s.call.error s.call.reason).1 = 0
    simp [outcome, reference, Quic.CloseTimer.reference]
    split <;> rfl
  · intro l s trace t entered run
    exact congrArg (fun w : Option Word => w.getD 0) run.2.2.2.2.2.2.2
  · intro l s trace t entered run
    exact (congrArg (fun w : Option Word => w.getD 0) run.2.2.2.2.1).trans entered.2.2.2.2.1
  · intro l s trace t entered run
    exact run.2.2.2.1
  · intro l s ent
    obtain ⟨init, assembly, platform, base, ret, _⟩ := ent
    have timerSite : s.call.timer.base = l.timer := by
      unfold EntryCall.base at base
      cases build : l.build <;>
        simp only [timerDistance, Linked.Load.base, Linked.Load.timer, Linked.sites,
          Linked.standaloneSites, Linked.combinedSites, build] at base ⊢ <;> bv_omega
    have callSite : relativeAddress s.call.timer.base 24 = l.timerCall := by
      cases build : l.build <;>
        simp only [timerSite, relativeAddress, Linked.Load.timer, Linked.Load.timerCall, Linked.sites,
          Linked.standaloneSites, Linked.combinedSites, build] <;> bv_omega
    have ptoSite : Quic.CloseTimer.RISCV64.ptoBase s.call.timer = l.pto := by
      cases build : l.build <;>
        simp only [Quic.CloseTimer.RISCV64.ptoBase, timerSite, Linked.Load.timer, Linked.Load.pto,
          Linked.sites, Linked.standaloneSites, Linked.combinedSites, build] <;> bv_omega
    have nextSite : Quic.CloseTimer.RISCV64.continuation s.call.timer = l.timerCall + 4 := by
      cases build : l.build <;>
        simp only [Quic.CloseTimer.RISCV64.continuation, timerSite, relativeAddress, Linked.Load.timer,
          Linked.Load.timerCall, Linked.sites, Linked.standaloneSites, Linked.combinedSites, build] <;> bv_omega
    obtain ⟨middle, t, tail, ran, frame, next, abi, mem, steps⟩ := equal s.placement s.call assembly platform
    have first : Fetched s.call.base s.machine (frontTrace s.placement s.call) middle := by rwa [init]
    let events := front s ++ tail
    refine ⟨events, {s with machine := t}, ⟨?_, ?_, ?_, abi⟩,
      ⟨timerSite, callSite, ptoSite, nextSite, middle, tail, first, rfl, ?_⟩, ?_⟩
    · refine ⟨tail, rfl, ?_⟩
      by_cases old : 3 ≤ (lifecycle s.placement s.call).toNat
      · rw [if_pos old] at next ⊢
        exact next.2
      · rw [if_neg old] at next ⊢
        exact transportSchedule assembly frame next.2.2
    · refine ⟨middle, tail, first, rfl, ?_⟩
      by_cases old : 3 ≤ (lifecycle s.placement s.call).toNat
      · rw [if_pos old] at next ⊢
        exact next
      · rw [if_neg old] at next ⊢
        exact next.2.2
    · change (fun m : RAMMachine => t.mem = m.mem) = fun m => (expectedMemory s.placement s.call).mem = m.mem
      rw [mem]
    · by_cases old : 3 ≤ (lifecycle s.placement s.call).toNat
      · rw [if_pos old] at next ⊢
        exact next
      · rw [if_neg old] at next ⊢
        exact ⟨next.1, next.1.link.trans (congrArg some ret), next.2.2⟩
    · simp only [events, front, List.length_append, List.length_map, Registered.steps]
      omega

#print axioms Quic.ConnClose.RISCV64.linux_baseline_equal

end Quic.ConnClose.RISCV64
