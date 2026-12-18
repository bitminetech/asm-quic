import Expected.QuicConnDrainX86_64Baseline
import Proofs.QuicConnDrainBaseline
import Proofs.QuicConnDrainX86_64Equal
import Proofs.QuicCloseTimerX86_64Baseline

namespace Quic.ConnDrain.X86_64

open X86
open Quic.PTOPeriod.Linked (Profile)
open Quic.PTOPeriodUncapped.X86_64 (address ambient)

set_option linter.unusedSimpArgs false

private theorem frontUnique {short : Bool} {base : Word} {s t u : Cpu} {a b}
    (x : Fetched short base s a t) (y : Fetched short base s b u) (len : a.length = b.length) : t = u := by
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

/-- Fetching the same linked prefix and optional timer tail determines the
    final machine itself, including volatile registers. -/
theorem historyUnique {p : Quic.PTOPeriod.Linked.Profile} {l : Quic.ConnDrain.Linked.Load p}
    {s t u : State} {a b : List Registered.Event}
    (ran : fetched l s a t) (observed : fetched l s b u) : b = a ∧ t.machine = u.machine := by
  obtain ⟨i, x, pre, ha, path⟩ := ran
  obtain ⟨j, y, pre₂, hb, path₂⟩ := observed
  have start := frontUnique pre pre₂ rfl
  subst j
  have pair : t.machine = u.machine ∧ y = x := by
    split at path <;> rename_i h <;> simp only [h, if_true, if_false] at path₂
    · exact ⟨path.1.trans path₂.1.symm, path₂.2.trans path.2.symm⟩
    · obtain ⟨m, n, _, begin₁, leaf, tail, tx⟩ := path
      obtain ⟨o, q, _, begin₂, leaf₂, tail₂, ty⟩ := path₂
      have atLeaf := Quic.CloseTimer.X86_64.localUnique begin₁ begin₂ rfl
      subst o
      have resumed := Quic.CloseTimer.X86_64.leafUnique leaf leaf₂ rfl
      subst q
      exact ⟨Quic.CloseTimer.X86_64.localUnique tail tail₂ rfl, ty.trans tx.symm⟩
  have same : b = a := by rw [hb, ha, pair.2]
  exact ⟨same,pair.1⟩

private theorem replay (p : Profile) : Registered.Replay (model p) := by
  intro l s t a ran b u observed
  obtain ⟨same,stop⟩ := historyUnique ran.2.1 observed
  rw [same]
  cases t
  cases u
  simp only at stop
  subst_vars
  exact ⟨rfl, ran.1, ran.2.1, ran.2.2.1, ran.2.2.2⟩

private theorem sameFront (p : Profile) (s t : State) (same : publicView s = publicView t) :
    frontTrace (short p) s.machine.rip s.machine = frontTrace (short p) t.machine.rip t.machine := by
  have base : s.machine.rip = t.machine.rip := congrArg Registered.Public.base same
  have conn : s.machine.regs.rdi = t.machine.regs.rdi := congrArg (·.timer.conn) same
  have error : s.machine.regs.rdx = t.machine.regs.rdx := congrArg Registered.Public.error same
  have stack : s.machine.regs.rsp = t.machine.regs.rsp := congrArg (·.timer.stack) same
  have life : lifecycle s.machine = lifecycle t.machine := congrArg Registered.Public.lifecycle same
  simp only [frontTrace, base, conn, error, stack, life]

private theorem deterministic (p : Profile)
    (timer : Quic.Baseline.Equal (Quic.CloseTimer.Registered.requirements p
      (Quic.CloseTimer.X86_64.model p))) :
    Registered.sameTrace (model p) := by
  intro s t a b same left right
  obtain ⟨ta, ltrace, left⟩ := left
  obtain ⟨tb, rtrace, right⟩ := right
  have life : lifecycle s.machine = lifecycle t.machine := congrArg Registered.Public.lifecycle same
  have views : Quic.CloseTimer.X86_64.publicView (timerEntryState s) =
      Quic.CloseTimer.X86_64.publicView (timerEntryState t) :=
    congrArg Registered.Public.timer same
  rw [ltrace, rtrace, sameFront _ _ _ same]
  rw [← life] at right
  by_cases old : 4 ≤ (lifecycle s.machine).toNat
  · rw [if_pos old] at left right
    rw [left, right]
  · rw [if_neg old] at left right
    rw [timer.priorContentsIndependent _ _ _ _ views left right]

private theorem frontBounded (p : Profile) (kind : p = .linuxX86 ∨ p = .macosX86 ∨ p = .windowsX86)
    (s : State) (e : Event) (seen : e ∈ frontTrace (short p) s.machine.rip s.machine) :
    Registered.BoundedAccess p (publicView s) e := by
  rcases kind with rfl | rfl | rfl <;>
    by_cases old : 4 ≤ (lifecycle s.machine).toNat <;> by_cases close : lifecycle s.machine = 3#64 <;>
    simp [frontTrace, old, close] at seen
  all_goals
    repeat' rcases seen with rfl | seen
    all_goals
      first | contradiction | simp [Registered.BoundedAccess, Registered.candidateReads,
        Registered.candidateWrites, publicView, Quic.CloseTimer.X86_64.publicView, plain, timerEntryState,
        Quic.CloseTimer.Registered.stackReads]

private theorem bounded (p : Profile) (kind : p = .linuxX86 ∨ p = .macosX86 ∨ p = .windowsX86)
    (timer : Quic.Baseline.Equal (Quic.CloseTimer.Registered.requirements p
      (Quic.CloseTimer.X86_64.model p))) :
    ∀ s trace, (model p).schedule s trace → ∀ e ∈ trace,
      Registered.BoundedAccess p ((model p).publicView s) e := by
  intro s trace scheduled e seen
  obtain ⟨tail, rfl, scheduled⟩ := scheduled
  rcases List.mem_append.mp seen with front | tailSeen
  · exact frontBounded p kind s e front
  · by_cases old : 4 ≤ (lifecycle s.machine).toNat
    · rw [if_pos old] at scheduled
      simp [scheduled] at tailSeen
    · rw [if_neg old] at scheduled
      obtain ⟨inside, _⟩ := timer.memoryBounds _ _ scheduled e tailSeen
      exact ⟨fun r hr => List.mem_append_right _ (inside.1 r hr),
        fun w hw => List.mem_append_right _ (inside.2 w hw)⟩

private theorem transportSchedule (s : State) (base : Word) (m t : Cpu)
    (ent : Entry (short p) base s.machine s.readable s.writable s.executable)
    (me : Quic.CloseTimer.X86_64.Entry (timerBase base) m s.readable s.writable s.executable)
    (conn : m.regs.rdi = s.machine.regs.rdi) (clock : m.regs.rsi = s.machine.regs.rsi)
    (sp : m.regs.rsp = s.machine.regs.rsp)
    (mem : m.mem = applyStores s.machine.mem (prefixStores s.machine))
    (trace : List Event) (history : TimerHistory (timerBase base) m trace t)
    (timer : Quic.Baseline.Equal (Quic.CloseTimer.Registered.requirements p
      (Quic.CloseTimer.X86_64.model p))) :
    Quic.CloseTimer.X86_64.schedule (timerEntryState s) trace := by
  let middle := { s with machine := m }
  have timing := stableTiming ent conn clock mem
  have originalReturn : m.mem.readSize .q m.regs.rsp = s.machine.mem.readSize .q s.machine.regs.rsp := by
    rw [mem, sp]
    exact stackRead ent
  have views : Quic.CloseTimer.X86_64.publicView middle =
      Quic.CloseTimer.X86_64.publicView (timerEntryState s) := by
    change (⟨m.rip, m.regs.rdi, m.regs.rsi, m.regs.rsp, m.mem.readSize .q m.regs.rsp,
      Quic.CloseTimer.X86_64.snapshot m, Quic.CloseTimer.X86_64.ptoInputs m⟩ :
      Quic.CloseTimer.Registered.Public) =
      ⟨timerBase s.machine.rip, s.machine.regs.rdi, s.machine.regs.rsi, s.machine.regs.rsp,
       s.machine.mem.readSize .q s.machine.regs.rsp, Quic.CloseTimer.X86_64.snapshot s.machine,
       Quic.CloseTimer.X86_64.ptoInputs s.machine⟩
    rw [ent.ip, me.ip, conn, clock, originalReturn, sp, timing.1, timing.2]
  obtain ⟨i, _, args, _, _, _, scheduleEq⟩ := history
  have actual : Quic.CloseTimer.X86_64.schedule middle trace :=
    ⟨i, args, by change trace = Quic.CloseTimer.X86_64.scheduleTrace m.rip m i; rwa [me.ip]⟩
  let entry := timerEntryState s
  have before : Quic.CloseTimer.X86_64.Entry (timerBase base) entry.machine
      s.readable s.writable s.executable := by
    unfold entry timerEntryState
    rw [ent.ip]
    exact ent.timer
  obtain ⟨j, _, _, rc, rs, rd, rsp, _, _, input, _, _, _⟩ :=
    Quic.CloseTimer.X86_64.prefix_ready (timerBase base) entry.machine s.readable s.writable s.executable before
  let candidate := Quic.CloseTimer.X86_64.scheduleTrace entry.machine.rip entry.machine j
  have expected : Quic.CloseTimer.X86_64.schedule entry candidate :=
    ⟨j, ⟨input, rc, rs, rd, rsp⟩, rfl⟩
  rw [timer.priorContentsIndependent _ _ _ _ views actual expected]
  exact expected

private theorem baselineFor (p : Profile) (kind : p = .linuxX86 ∨ p = .macosX86 ∨ p = .windowsX86)
    (timer : Quic.Baseline.Equal (Quic.CloseTimer.Registered.requirements p
      (Quic.CloseTimer.X86_64.model p))) :
    Quic.Baseline.Equal (Registered.requirements p (model p)) := by
  refine Registered.baseline (model p) (replay p) ?_ ?_ (deterministic p timer) (bounded p kind timer) ?_ ?_ ?_
  · intro s
    change (outcome (s.machine.mem.readSize .q) s.machine.regs.rdi s.machine.regs.rdx s.machine.regs.rsi).1 = 0
    simp [outcome, reference, Quic.CloseTimer.reference]
    split <;> rfl
  · intro l s trace t entered run
    exact run.2.2.2.2.2.1
  · intro l s trace t entered run
    exact run.2.2.2.2.1.trans entered.2.1
  · intro l s trace t entered run
    exact ⟨run.2.2.2.1.1, run.2.2.2.1.2.2⟩
  · intro l s ent
    let b := l.base
    have timerSite : timerBase b = l.timer := by
      rcases kind with rfl | rfl | rfl <;>
        simp only [b, timerBase, Linked.Load.base, Linked.Load.timer, Linked.sites] <;> bv_omega
    have callSite : l.timer + 43 = l.timerCall := by
      rcases kind with rfl | rfl | rfl <;>
        simp only [Linked.Load.timer, Linked.Load.timerCall, Linked.sites] <;> bv_omega
    have ptoSite : Quic.CloseTimer.X86_64.ptoBase l.timer = l.pto := by
      rcases kind with rfl | rfl | rfl <;>
        simp only [Quic.CloseTimer.X86_64.ptoBase, Linked.Load.timer, Linked.Load.pto, Linked.sites] <;> bv_omega
    have bound : Registered.steps p = 73 := by rcases kind with rfl | rfl | rfl <;> rfl
    obtain ⟨middle, t, tail, front, savedMid, next, saved, pc, status, sp, mem, len⟩ :=
      equal (short p) b s.machine s.readable s.writable s.executable ent.1
    let trace := frontTrace (short p) b s.machine ++ tail
    refine ⟨trace, { s with machine := t }, ⟨?_, ?_, ?_, saved, pc, status, sp⟩,
      ⟨timerSite, callSite, ptoSite, middle, tail, front, rfl, ?_⟩, ?_⟩
    · refine ⟨tail, by rw [ent.1.ip], ?_⟩
      by_cases old : 4 ≤ (lifecycle s.machine).toNat
      · rw [if_pos old] at next ⊢
        exact next.2
      · rw [if_neg old] at next ⊢
        obtain ⟨entry, conn, clock, sp, mem, history⟩ := next
        exact transportSchedule s b middle t ent.1 entry conn clock sp mem tail history timer
    · refine ⟨middle, tail, front, rfl, ?_⟩
      by_cases old : 4 ≤ (lifecycle s.machine).toNat
      · rw [if_pos old] at next ⊢
        exact next
      · rw [if_neg old] at next ⊢
        rw [← timerSite]
        exact next.2.2.2.2.2
    · change t.mem = expectedMemory s.machine.rip s.machine
      rw [ent.1.ip]
      exact mem
    · by_cases old : 4 ≤ (lifecycle s.machine).toNat
      · rw [if_pos old] at next ⊢
        exact next
      · rw [if_neg old] at next ⊢
        rw [← timerSite]
        obtain ⟨entry, conn, clock, sp, mem, history⟩ := next
        have originalReturn : middle.mem.readSize .q middle.regs.rsp = l.returnPC := by
          rw [mem, sp]
          exact (stackRead ent.1).trans ent.2.1
        exact ⟨entry, conn, clock, sp, originalReturn, history⟩
    · rw [bound]
      exact Nat.le_trans len (by decide)

theorem linux_baseline_equal : LinuxBaseline :=
  baselineFor _ (by simp) Quic.CloseTimer.X86_64.linux_baseline_equal

theorem macos_baseline_equal : MacosBaseline :=
  baselineFor _ (by simp) Quic.CloseTimer.X86_64.macos_baseline_equal

theorem windows_baseline_equal : WindowsBaseline :=
  baselineFor _ (by simp) Quic.CloseTimer.X86_64.windows_baseline_equal

#print axioms Quic.ConnDrain.X86_64.linux_baseline_equal
#print axioms Quic.ConnDrain.X86_64.macos_baseline_equal
#print axioms Quic.ConnDrain.X86_64.windows_baseline_equal

end Quic.ConnDrain.X86_64
