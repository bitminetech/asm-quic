import Expected.QuicPhaseStartX86_64Baseline
import Proofs.QuicPhaseStartBaseline
import Proofs.QuicPhaseStartX86_64Equal
import Proofs.QuicPhaseStartX86_64Prefix

namespace Quic.PhaseStart.X86_64
open X86
open Quic.PTOPeriodUncapped.X86_64 (address)

private theorem localUnique {base : Word} {s t u : Cpu} {a b}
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

private theorem leafUnique {base : Word} {s t u : Cpu} {a b}
    (x : Quic.PTOPeriodUncapped.X86_64.FetchedFull base s a t) (y : Quic.PTOPeriodUncapped.X86_64.FetchedFull base s b u) (len : a.length = b.length) : t = u := by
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
  rw [same]
  cases t
  cases u
  simp only at stop
  subst_vars
  refine ⟨rfl, ran.1, ?_, ?_, ?_⟩
  · exact ran.2.1
  · exact ran.2.2.1
  · exact ran.2.2.2

private theorem publicSchedule (p : Quic.PTOPeriod.Linked.Profile) : Registered.sameTrace (model p) := by
  intro s t a b same sa sb
  obtain ⟨i, ⟨iv, ic, ia, io, isp⟩, ha⟩ := sa
  obtain ⟨j, ⟨jv, jc, ja, jo, jsp⟩, hb⟩ := sb
  rw [ha, hb]
  have base : s.machine.rip = t.machine.rip := congrArg Registered.Public.base same
  have conn : s.machine.regs.rdi = t.machine.regs.rdi := congrArg Registered.Public.conn same
  have clock : s.machine.regs.rsi = t.machine.regs.rsi := congrArg Registered.Public.clock same
  have stack : s.machine.regs.rsp = t.machine.regs.rsp := congrArg Registered.Public.stack same
  have now : snapshot s.machine = snapshot t.machine := congrArg Registered.Public.now same
  have words : ptoInputs s.machine = ptoInputs t.machine := congrArg Registered.Public.values same
  have frame : stackBase s.machine = stackBase t.machine := congrArg (· - 48) stack
  have leaf := Quic.PTOPeriodUncapped.X86_64.public_trace (ptoBase t.machine.rip) i j
    (iv.trans (words.trans jv.symm)) (ic.trans (conn.trans jc.symm))
    (ia.trans ((congrArg (· + 24) frame).trans ja.symm))
    (io.trans ((congrArg (· + 32) frame).trans jo.symm))
    (isp.trans (frame.trans jsp.symm))
  simp only [scheduleTrace, prefixTrace, suffixTrace, readClockTrace, storesTrace, postPeriod,
    base, conn, clock, stack, frame, now, words, leaf]

private theorem pureDeadline (b now : Word) (v : Option Word) :
    ∀ e ∈ deadlineTrace b now v, e.2 = (none, none) := by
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
    (kind : p = .linuxX86 ∨ p = .macosX86 ∨ p = .windowsX86) :
    ∀ s trace, (model p).schedule s trace → ∀ e ∈ trace,
      Registered.BoundedAccess p ((model p).publicView s) e := by
  intro s trace schedule e he
  obtain ⟨initial, ⟨_, conn, space, out, stack⟩, scheduled⟩ := schedule
  rw [scheduled] at he
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp he
  simp only [scheduleTrace, List.mem_append] at hv
  rcases kind with rfl | rfl | rfl <;>
    (rcases hv with (front | leaf) | tail
     · simp [prefixTrace] at front
       rcases front with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
         simp [Registered.BoundedAccess, Registered.embed, model, publicView, Registered.timerWrites,
           Registered.timerReads, Registered.stackWrites, Registered.stackReads, stackBase]
     · rcases Quic.PTOPeriodUncapped.X86_64.trace_access _ initial v leaf with allowed | ret
       · exact Registered.pto_access _ v allowed conn
           (by simp [Quic.PTOPeriodUncapped.X86_64.arguments, space, model, publicView, Registered.stackReads,
             Registered.stackWrites, stackBase])
           (by simp [Quic.PTOPeriodUncapped.X86_64.arguments, out, model, publicView, Registered.stackWrites, stackBase])
       · have read := congrArg Prod.fst ret
         have write := congrArg Prod.snd ret
         simp [Registered.BoundedAccess, Registered.embed, model, publicView, Registered.timerReads,
           Registered.stackReads, Registered.stackWrites, read, write, stack, stackBase]
     · simp only [suffixTrace, List.mem_append] at tail
       rcases tail with ((start | clock) | date) | stores
       · simp at start
         rcases start with rfl | rfl <;> simp [Registered.BoundedAccess, Registered.embed, plain]
       · cases h : postPeriod s.machine <;> simp [h, readClockTrace] at clock
         rcases clock with rfl | rfl | rfl <;>
           simp [Registered.BoundedAccess, Registered.embed, model, publicView, Registered.timerReads,
             Registered.stackReads, Registered.stackWrites, stackBase]
       · have h := pureDeadline _ _ _ v date
         simp [Registered.BoundedAccess, Registered.embed, show v.2.1 = none from congrArg Prod.fst h,
           show v.2.2 = none from congrArg Prod.snd h]
       · simp [storesTrace] at stores
         rcases stores with rfl | rfl | rfl | rfl | rfl <;>
           simp [Registered.BoundedAccess, Registered.embed, model, publicView, Registered.timerWrites,
             Registered.stackWrites, Registered.stackReads, previousUntilOffset, stackBase, plain])

private theorem baselineFor (p : Quic.PTOPeriod.Linked.Profile)
    (kind : p = .linuxX86 ∨ p = .macosX86 ∨ p = .windowsX86) :
    Quic.Baseline.Equal (Registered.requirements p (model p)) := by
  refine Registered.baseline (model p) (replay p) ?_ (publicSchedule p) (bounded p kind) ?_ ?_ ?_
  · intro l s trace t ent run
    exact run.2.2.2.2.2.1
  · intro l s trace t ent run
    exact run.2.2.2.1.trans ent.2.1
  · intro l s trace t ent run
    exact ⟨run.2.2.2.2.2.2.1, run.2.2.2.2.2.2.2.2⟩
  · intro l s ent
    let b := l.base
    have e := ent.1
    have linkedPTO : ptoBase b = l.pto := by
      rcases kind with rfl | rfl | rfl <;> simp only [b, Registered.Load.base,
        Registered.Load.pto, Linked.sites, ptoBase] <;> bv_omega
    have linkedRet : continuation b = l.continuation := by
      rcases kind with rfl | rfl | rfl <;> simp only [b, Registered.Load.base,
        Registered.Load.continuation, Linked.sites, continuation, address] <;> bv_omega
    obtain ⟨i, front, initMem, conn, space, out, sp, ready, io, inputs, link, saved, amb⟩ :=
      prefix_ready b s.machine s.readable s.writable s.executable e
    obtain ⟨mid, leaf, leafMem, ⟨leafStatus, leafSP, leafPC, leafLive, leafSaved, leafAmbient⟩, leafBound⟩ :=
      Quic.PTOPeriodUncapped.X86_64.equal (ptoBase b) i s.readable s.writable s.executable ready io
    have middle : mid.mem = throughCallMemory b s.machine := by
      rw [leafMem]
      unfold Quic.PTOPeriodUncapped.X86_64.referenceMemory throughCallMemory
      rw [inputs, out, initMem]
      cases (Quic.PTOPeriodUncapped.result (ptoInputs s.machine)).2 <;> rfl
    obtain ⟨final, tail, pc, stack, live, ok, regs, ambient, mem, tailBound⟩ :=
      suffix_equal b s.machine mid s.readable s.writable s.executable e (leafPC.trans link)
        (leafSP.trans (congrArg (· + 8) sp)) leafLive (leafStatus.trans (congrArg (fun v => (Quic.PTOPeriodUncapped.result v).1) inputs)) middle
    have args : LeafArgs s.machine i := ⟨inputs, conn, space, out, sp⟩
    let trace := scheduleTrace b s.machine i
    have base : s.machine.rip = b := e.ip
    have result : final.mem = expectedMemory b s.machine := by
      let store (v : Word) := (throughCallMemory b s.machine).writeSize .q
        (s.machine.regs.rdi + previousUntilOffset) v
      exact mem.trans (congrArg store (arithmetic_equal (snapshot s.machine) (ptoInputs s.machine).smooth
        (ptoInputs s.machine).variance (ptoInputs s.machine).delay (ptoInputs s.machine).count))
    refine ⟨trace, { s with machine := final }, ⟨?_, ?_, ?_, pc, stack, ok, live,
      regs.trans (leafSaved.trans saved), ambient.trans (leafAmbient.trans amb)⟩,
      ⟨linkedPTO, linkedRet, i, mid, args, front, linkedPTO ▸ ready, io, link.trans linkedRet,
        (leafPC.trans link).trans linkedRet, linkedPTO ▸ leaf, tail, rfl⟩, ?_⟩
    · exact ⟨i, args, by rw [base]⟩
    · change fetched s trace _
      unfold fetched
      rw [base]
      exact ⟨i, mid, front, leaf, tail, rfl⟩
    · change final.mem = expectedMemory s.machine.rip s.machine
      rw [base]
      exact result
    · have max : Registered.steps p = 59 := by rcases kind with rfl | rfl | rfl <;> rfl
      simp only [trace, scheduleTrace, List.length_map, List.length_append, prefixTrace, List.length_cons,
        List.length_nil, max]
      omega

theorem linux_baseline_equal : LinuxBaseline := baselineFor _ (by simp)
theorem macos_baseline_equal : MacosBaseline := baselineFor _ (by simp)
theorem windows_baseline_equal : WindowsBaseline := baselineFor _ (by simp)

#print axioms Quic.PhaseStart.X86_64.linux_baseline_equal
#print axioms Quic.PhaseStart.X86_64.macos_baseline_equal
#print axioms Quic.PhaseStart.X86_64.windows_baseline_equal

end Quic.PhaseStart.X86_64
