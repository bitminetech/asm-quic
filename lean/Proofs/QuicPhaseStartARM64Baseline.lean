import Expected.QuicPhaseStartARM64Baseline
import Proofs.QuicPhaseStartBaseline
import Proofs.QuicPhaseStartARM64Equal

namespace Quic.PhaseStart.ARM64
open Quic.CloseTimer (checkedDeadline checkedAdd)
open Arm64
open Quic.PTOPeriodUncapped.ARM64 (addr ptr)

private theorem localUnique {base : Program} {s t u : State} {a b}
    (x : Fetched base s a t) (y : Fetched base s b u) (len : a.length = b.length) : t = u := by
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

private theorem replay (p : Quic.PTOPeriod.Linked.Profile) : Registered.Replay (model p) := by
  intro s t a ran b u observed len
  have first := ran.2.1
  obtain ⟨i, j, pre, leaf, tail, ha⟩ := first
  obtain ⟨k, l, pre₂, leaf₂, tail₂, hb⟩ := observed
  have start := localUnique pre pre₂ rfl
  subst k
  have middle := leafUnique leaf leaf₂ rfl
  subst l
  have stop := localUnique tail tail₂ rfl
  have same := hb.trans ha.symm
  subst u
  rw [same]
  exact ⟨rfl, ran⟩

private theorem publicSchedule (p : Quic.PTOPeriod.Linked.Profile) : Registered.sameTrace (model p) := by
  intro s t a b same sa sb
  obtain ⟨i, ⟨iv, ic, ia, io⟩, ha⟩ := sa
  obtain ⟨j, ⟨jv, jc, ja, jo⟩, hb⟩ := sb
  rw [ha, hb]
  have base : s.pc = t.pc := congrArg Registered.Public.base same
  have conn : ptr s 0 = ptr t 0 := congrArg Registered.Public.conn same
  have clock : ptr s 1 = ptr t 1 := congrArg Registered.Public.clock same
  have stack : s.sp = t.sp := congrArg Registered.Public.stack same
  have now : snapshot s = snapshot t := congrArg Registered.Public.now same
  have words : ptoInputs s = ptoInputs t := congrArg Registered.Public.values same
  have frame : stackBase s = stackBase t := congrArg (· - 48) stack
  have leaf := Quic.PTOPeriodUncapped.ARM64.public_trace (ptoBase t.pc) i j
    (iv.trans (words.trans jv.symm)) (ic.trans (conn.trans jc.symm))
    (ia.trans ((congrArg (· + 32) frame).trans ja.symm))
    (io.trans ((congrArg (· + 40) frame).trans jo.symm))
  simp only [scheduleTrace, prefixTrace, suffixTrace, postPeriod, base, conn, clock, frame, now, words, leaf]

private theorem pureDeadline (b now : Word) (v : Option Word) :
    ∀ e ∈ deadlineTrace b now v, e.2 = ([], []) := by
  unfold deadlineTrace
  split
  · simp [plain]
  · split
    · simp [additionTrace, plain]
    · split
      · simp [additionTrace, plain]
      · split
        · simp [additionTrace, plain]
        · split <;> simp [additionTrace, plain]

private theorem bounded (p : Quic.PTOPeriod.Linked.Profile)
    (kind : p = .linuxArm ∨ p = .macosArm ∨ p = .windowsArm) :
    ∀ s trace, (model p).schedule s trace → ∀ e ∈ trace,
      Registered.BoundedAccess p ((model p).publicView s) e := by
  intro s trace schedule e he
  obtain ⟨initial, ⟨_, conn, space, out⟩, scheduled⟩ := schedule
  rw [scheduled] at he
  simp only [scheduleTrace, List.mem_append] at he
  rcases kind with rfl | rfl | rfl <;>
    (rcases he with (front | leaf) | tail
     · simp [prefixTrace] at front
       rcases front with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
         simp [Registered.BoundedAccess, model, publicView, Registered.timerWrites,
           Registered.timerReads, Registered.stackWrites, Registered.stackReads, stackBase]
     · obtain ⟨v, member, rfl⟩ := List.mem_map.mp leaf
       exact Registered.pto_access _ v (Quic.PTOPeriodUncapped.ARM64.trace_access _ initial v member) conn
         (by
           change (ptr initial 1, 8) ∈ Registered.stackReads _ (publicView s)
           rw [space]
           simp [publicView, Registered.stackReads, Registered.stackWrites, stackBase])
         (by
           change (ptr initial 2, 8) ∈ Registered.stackWrites _ (publicView s)
           rw [out]
           simp [publicView, Registered.stackWrites, stackBase])
     · simp only [suffixTrace, List.mem_append] at tail
       rcases tail with ((start | clock) | date) | stores
       · simp at start
         subst e
         simp [Registered.BoundedAccess, plain]
       · cases h : postPeriod s <;> simp [h] at clock
         rcases clock with rfl | rfl | rfl <;>
           simp [Registered.BoundedAccess, model, publicView, Registered.timerReads,
             Registered.stackReads, Registered.stackWrites, stackBase]
       · have h := pureDeadline _ _ _ e date
         simp [Registered.BoundedAccess, show e.2.1 = [] from congrArg Prod.fst h,
           show e.2.2 = [] from congrArg Prod.snd h]
       · simp at stores
         rcases stores with rfl | rfl | rfl | rfl | rfl <;>
           simp [Registered.BoundedAccess, model, publicView, Registered.timerWrites,
             Registered.stackWrites, Registered.stackReads, previousUntilOffset, stackBase, plain])

private theorem baselineFor (p : Quic.PTOPeriod.Linked.Profile)
    (kind : p = .linuxArm ∨ p = .macosArm ∨ p = .windowsArm) :
    Quic.Baseline.Equal (Registered.requirements p (model p)) := by
  refine Registered.baseline (model p) (replay p) ?_ (publicSchedule p) (bounded p kind) ?_ ?_ ?_
  · intro l s trace t ent run
    exact run.2.2.2.2.2.2.1
  · intro l s trace t ent run
    exact run.2.2.2.1.trans ent.2.1
  · intro l s trace t ent run
    exact ⟨run.2.2.2.2.2.1, run.2.2.2.2.2.2.2.2.2.2⟩
  · intro l s ent
    let base := l.base
    have e := ent.1
    have linkedPTO : ptoBase base = l.pto := by
      rcases kind with rfl | rfl | rfl <;> simp only [base, Registered.Load.base,
        Registered.Load.pto, Linked.sites, ptoBase] <;> bv_omega
    have linkedRet : continuation base = l.continuation := by
      rcases kind with rfl | rfl | rfl <;> simp only [base, Registered.Load.base,
        Registered.Load.continuation, Linked.sites, continuation, addr] <;> bv_omega
    obtain ⟨initial, ⟨conn, space⟩, prep⟩ := prepared_ready base s e
    obtain ⟨resumed, history, memory, normal, steps⟩ :=
      Quic.PTOPeriodUncapped.ARM64.equal (ptoBase base) initial prep.callEntry
    have atContinuation := normal.1.trans prep.link
    have sp := normal.2.1.trans prep.stack
    have status : ptr resumed 0 = (Quic.PTOPeriodUncapped.result (ptoInputs s)).1 := by
      rw [normal.2.2.2.1, prep.inputs]
    have resumedMemory : resumed.mem = throughCallMemory s := by
      rw [memory]
      unfold Quic.PTOPeriodUncapped.ARM64.referenceMemory throughCallMemory
      rw [prep.inputs, prep.memory, prep.output]
      cases (Quic.PTOPeriodUncapped.result (ptoInputs s)).2 <;> rfl
    obtain ⟨final, tail, pc, stack, alive, ok, fp, lr, regs, ambient, mem, tailSteps⟩ :=
      suffix_equal base s resumed e atContinuation sp normal.2.2.1 status resumedMemory
    have args : LeafArgs s initial := ⟨prep.inputs, conn, space, prep.output⟩
    have saved r low high : ptr final r = ptr s r :=
      (regs r low high).trans ((normal.2.2.2.2.1 r (by omega)).trans (prep.registers r low high))
    have effects : Quic.PTOPeriodUncapped.ARM64.ambient final = Quic.PTOPeriodUncapped.ARM64.ambient s := by
      have projection : (Quic.PTOPeriodUncapped.ARM64.ambient final).writeReg64 .sp s.sp =
          (Quic.PTOPeriodUncapped.ARM64.ambient resumed).writeReg64 .sp s.sp := by
        have eq := congrArg (fun st : State => st.writeReg64 .sp s.sp) ambient
        exact eq
      have useStack : (Quic.PTOPeriodUncapped.ARM64.ambient final).writeReg64 .sp s.sp =
          Quic.PTOPeriodUncapped.ARM64.ambient final := by
        simp [Quic.PTOPeriodUncapped.ARM64.ambient, State.writeReg64, stack]
      rw [← useStack, projection, normal.2.2.2.2.2, prep.ambient]
    have result : final.mem = expectedMemory s := by
      rw [mem]
      unfold finalMemory expectedMemory postPeriod reference
      have deadlineEq : checkedDeadline (snapshot s) (Quic.PTOPeriodUncapped.result (ptoInputs s)).2 =
          deadline (snapshot s) (ptoInputs s).smooth (ptoInputs s).variance (ptoInputs s).delay (ptoInputs s).count :=
        arithmetic_equal (snapshot s) (ptoInputs s).smooth (ptoInputs s).variance (ptoInputs s).delay (ptoInputs s).count
      rw [deadlineEq]
    let trace := scheduleTrace base s initial
    refine ⟨trace, final, ⟨?_, ?_, result, pc, stack, alive, ok, fp, lr, saved, effects⟩,
      ⟨linkedPTO, linkedRet, initial, resumed, args, prep, prep.link.trans linkedRet,
        atContinuation.trans linkedRet, linkedPTO ▸ history, tail, rfl⟩, ?_⟩
    · exact ⟨initial, args, by rw [e.pc]⟩
    · change fetched s trace final
      unfold fetched
      rw [e.pc]
      exact ⟨initial, resumed, prep.history, history, tail, rfl⟩
    · have max : Registered.steps p = 59 := by rcases kind with rfl | rfl | rfl <;> rfl
      simp only [trace, scheduleTrace, List.length_append, List.length_map, prefixTrace,
        List.length_cons, List.length_nil, max]
      omega

theorem linux_baseline_equal : LinuxBaseline := baselineFor _ (by simp)
theorem macos_baseline_equal : MacosBaseline := baselineFor _ (by simp)
theorem windows_baseline_equal : WindowsBaseline := baselineFor _ (by simp)

#print axioms Quic.PhaseStart.ARM64.linux_baseline_equal
#print axioms Quic.PhaseStart.ARM64.macos_baseline_equal
#print axioms Quic.PhaseStart.ARM64.windows_baseline_equal

end Quic.PhaseStart.ARM64
