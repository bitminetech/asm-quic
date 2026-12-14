import Expected.QuicPhaseStartRISCV64Baseline
import Proofs.QuicPhaseStartBaseline
import Proofs.QuicPhaseStartRISCV64Equal

noncomputable section
namespace Quic.PhaseStart.RISCV64
open LeanRV64D
open Quic.RISCV64.LinuxRAM
open Quic.PTOPeriodUncapped.RISCV64 (relativeAddress)

private theorem localUnique {base : Word} {s t u : RAMMachine} {a b}
    (x : Fetched base s a t) (y : Fetched base s b u) (len : a.length = b.length) : t = u := by
  induction x generalizing b u with
  | done => cases y <;> simp_all
  | next obs step _ ih =>
    cases y with
    | done => simp at len
    | next obs₂ step₂ rest =>
      have eq := step.symm.trans step₂
      injection eq
      subst_vars
      exact ih rest (Nat.succ.inj len)

private theorem leafUnique {base : Word} {s t u : RAMMachine} {a b}
    (x : Quic.PTOPeriodUncapped.RISCV64.FetchedFull base s a t) (y : Quic.PTOPeriodUncapped.RISCV64.FetchedFull base s b u) (len : a.length = b.length) : t = u := by
  induction x generalizing b u with
  | done => cases y <;> simp_all
  | next obs step _ ih =>
    cases y with
    | done => simp at len
    | next obs₂ step₂ rest =>
      have eq := step.symm.trans step₂
      injection eq
      subst_vars
      exact ih rest (Nat.succ.inj len)

private theorem leafEvents {base : Word} {s t u : RAMMachine} {a b}
    (x : Quic.PTOPeriodUncapped.RISCV64.FetchedFull base s a t)
    (y : Quic.PTOPeriodUncapped.RISCV64.FetchedFull base s b u)
    (len : a.length = b.length) : a = b := by
  induction x generalizing b u with
  | done => cases y <;> simp_all
  | next obs step _ ih =>
    cases y with
    | done => simp at len
    | next obs₂ step₂ rest =>
      have eq := step.symm.trans step₂
      have head := Option.some.inj (obs.symm.trans obs₂)
      injection eq
      subst_vars
      rw [ih rest (Nat.succ.inj len)]

private theorem replay : Registered.Replay model := by
  intro s t a ran b u observed len
  have first := ran.2.1
  obtain ⟨i, j, pre, leaf, tail, ha⟩ := first
  obtain ⟨k, l, pre₂, leaf₂, tail₂, hb⟩ := observed
  have start := localUnique pre pre₂ rfl
  rw [← start] at leaf₂
  rw [ha, hb] at len
  simp only [scheduleTrace, List.length_map, List.length_append] at len
  have middle := leafUnique leaf leaf₂ (by omega)
  subst l
  have stop := localUnique tail tail₂ rfl
  have same : b = a := by
    have leafTrace : Quic.PTOPeriodUncapped.RISCV64.fullTrace i =
        Quic.PTOPeriodUncapped.RISCV64.fullTrace k := by
      exact leafEvents leaf leaf₂ (by omega)
    rw [ha, hb]
    simp only [scheduleTrace, leafTrace]
  rw [same]
  cases t
  cases u
  simp only at stop
  subst_vars
  refine ⟨rfl, ran.1, ?_, ?_, ?_⟩
  · exact ran.2.1
  · exact ran.2.2.1
  · exact ran.2.2.2

private theorem publicSchedule : Registered.sameTrace model := by
  intro s t a b same sa sb
  obtain ⟨i, ⟨iv, ib, ic, ia, io, _⟩, ha⟩ := sa
  obtain ⟨j, ⟨jv, jb, jc, ja, jo, _⟩, hb⟩ := sb
  rw [ha, hb]
  have base : s.call.base = t.call.base := congrArg Registered.Public.base same
  have conn : s.call.conn = t.call.conn := congrArg Registered.Public.conn same
  have clock : s.call.clock = t.call.clock := congrArg Registered.Public.clock same
  have stack : s.call.stack = t.call.stack := congrArg Registered.Public.stack same
  have now : snapshot s.placement s.call = snapshot t.placement t.call := congrArg Registered.Public.now same
  have words : ptoInputs s.placement s.call = ptoInputs t.placement t.call :=
    congrArg Registered.Public.values same
  have slots (n : Nat) : slot s.call n = slot t.call n := by simp only [slot, frameBase, stack]
  have leaf := Quic.PTOPeriodUncapped.RISCV64.public_trace i j (iv.trans (words.trans jv.symm))
    (ib.trans ((show ptoBase s.call = ptoBase t.call by simp only [ptoBase, base]).trans jb.symm))
    (ic.trans (conn.trans jc.symm)) (ia.trans ((slots 3).trans ja.symm)) (io.trans ((slots 4).trans jo.symm))
  have deadline (now : Word) (v : Option Word) : deadlineTrace s.call now v = deadlineTrace t.call now v := by
    simp only [deadlineTrace, addTrace, plain, base]
  simp only [scheduleTrace, prefixTrace, suffixTrace, loadsTrace, finishTrace, plain, postPeriod,
    base, conn, clock, slots, now, words, leaf, deadline]

private theorem pureDeadline (c : Call) (now : Word) (v : Option Word) :
    ∀ e ∈ deadlineTrace c now v, e.2 = (none, none) := by
  unfold deadlineTrace
  split
  · simp [plain]
  · split
    · simp [addTrace, plain]
    · split
      · simp [addTrace, plain]
      · split
        · simp [addTrace, plain]
        · split <;> simp [addTrace, plain]

private theorem bounded :
    ∀ s trace, model.schedule s trace → ∀ e ∈ trace,
      Registered.BoundedAccess .linuxRV (model.publicView s) e := by
  intro s trace schedule e he
  obtain ⟨ctx, ⟨_, _, conn, space, out, _⟩, scheduled⟩ := schedule
  rw [scheduled] at he
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
  simp only [scheduleTrace, List.mem_append] at hv
  rcases hv with (front | leaf) | tail
  · simp [prefixTrace] at front
    rcases front with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [Registered.BoundedAccess, Registered.embed, model, publicView, Registered.timerWrites,
        Registered.timerReads, Registered.stackWrites, Registered.stackReads, slot, frameBase,
        relativeAddress, BitVec.add_zero]
  · exact Registered.pto_access _ v (Quic.PTOPeriodUncapped.RISCV64.trace_access ctx v leaf) conn
      (by simp [space, model, publicView, Registered.stackReads, Registered.stackWrites, slot,
        frameBase, relativeAddress])
      (by simp [out, model, publicView, Registered.stackWrites, slot, frameBase, relativeAddress])
  · simp only [suffixTrace, List.mem_append] at tail
    rcases tail with ((start | clock) | date) | stores
    · simp at start
      subst v
      simp [Registered.BoundedAccess, Registered.embed, plain]
    · cases h : postPeriod s.placement s.call <;> simp [h, loadsTrace] at clock
      rcases clock with rfl | rfl | rfl <;>
        simp [Registered.BoundedAccess, Registered.embed, model, publicView, Registered.timerReads,
          Registered.stackReads, Registered.stackWrites, slot, frameBase, relativeAddress]
    · have h := pureDeadline _ _ _ v date
      simp [Registered.BoundedAccess, Registered.embed, show v.2.1 = none from congrArg Prod.fst h,
        show v.2.2 = none from congrArg Prod.snd h]
    · simp [finishTrace] at stores
      rcases stores with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        simp [Registered.BoundedAccess, Registered.embed, model, publicView, Registered.timerWrites,
          Registered.stackWrites, Registered.stackReads, previousUntilOffset, plain,
          slot, frameBase, relativeAddress, BitVec.add_zero]

theorem linux_baseline_equal : LinuxBaseline := by
  refine Registered.baseline model replay ?_ publicSchedule bounded ?_ ?_ ?_
  · intro l s trace t ent run
    exact congrArg (fun w : Option Word => w.getD 0) run.2.2.2.2.2.2.2
  · intro l s trace t ent run
    exact (congrArg (fun w : Option Word => w.getD 0) run.2.2.2.2.1).trans ent.2.2.2.2.1
  · intro l s trace t ent run
    exact run.2.2.2.1
  · intro l s ent
    obtain ⟨init, e, ⟨ram⟩, base, _, _, _, _⟩ := ent
    obtain ⟨ctx, resumed, trace, front, call, pto, ra, inputs, assembled, frontSteps,
      pc, sp, status, mem, frame, conn, space, out, ⟨output⟩⟩ :=
      through_call_ready s.placement s.call e ram
    obtain ⟨final, tail, preserved, atCaller, lr, stack, ok, result, tailSteps⟩ :=
      suffix_equal s.placement s.call resumed e frame pc sp status mem
    have linkedPTO : ptoBase s.call = l.pto := by
      simp only [ptoBase, base, Registered.Load.base, Registered.Load.pto, Linked.sites]
      bv_omega
    have linkedRet : continuation s.call = l.continuation := by
      simp only [continuation, base, Registered.Load.base, Registered.Load.continuation, Linked.sites,
        relativeAddress]
      bv_omega
    have args : LeafArgs s ctx := ⟨inputs, pto, conn, space, out, ra⟩
    have resultEq : final.mem = (expectedMemory s.placement s.call).mem := by
      let p := s.placement
      let c := s.call
      have arithmetic := arithmetic_equal (snapshot p c) (ptoInputs p c).smooth (ptoInputs p c).variance
        (ptoInputs p c).delay (ptoInputs p c).count
      exact result.trans (congrArg (fun date => (finishMemory p c (throughCallMemory p c) date).mem) arithmetic)
    let events := scheduleTrace s ctx
    refine ⟨events, { s with machine := final }, ⟨⟨ctx, args, rfl⟩, ⟨ctx, resumed, ?_, call, tail, rfl⟩,
      ?_, preserved, atCaller, lr, stack, ok⟩,
      ⟨linkedPTO, linkedRet, ctx, output, resumed, args, ?_, ?_, linkedPTO ▸ call, tail, rfl⟩, ?_⟩
    · simpa only [init] using front
    · change (fun m : RAMMachine => final.mem = m.mem) = fun m => (expectedMemory s.placement s.call).mem = m.mem
      rw [resultEq]
    · simpa only [init] using front
    · exact pc.trans (congrArg some linkedRet)
    · simp only [events, scheduleTrace, List.length_map, ← assembled, List.length_append, Registered.steps]
      omega

#print axioms Quic.PhaseStart.RISCV64.linux_baseline_equal

end Quic.PhaseStart.RISCV64
