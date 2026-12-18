import Proofs.QuicRxLimitsARM64Execution
import Proofs.QuicRxLimitsARM64Results

namespace Quic.RxLimits.ARM64

open Arm64 Baseline
open Quic.Put24.Contract (Load LoadPreserved)

def callTrace (p : Public) : List Access :=
  (route p.state p.request).map (expectedObservation p)

theorem callExecution (os : OS) (l : Load os.profile) (s : State)
    (loaded : Loaded os l s) :
    let p := publicKey (os := os) l s
    ∃ t, Executes p.entry p.returnPC (callTrace p) s t ∧
      preserved s t ∧ t.pc = p.returnPC ∧ t.status = .Running ∧
      t.readReg64 .x0 = status ∧ t.mem = modifiedMemory p s.mem := by
  let p := publicKey (os := os) l s
  let rows := route p.state p.request
  let t := along p s rows
  have valid : ∀ i ∈ rows, i < 40 :=
    fun i hi => of_decide_eq_true (List.all_eq_true.mp (route_valid p.state p.request).1 i hi)
  obtain ⟨plan, returnAt, statusEq, memEq⟩ := closed_plan os l s loaded
  obtain ⟨execution, frame⟩ :=
    plan_exec os p loaded.geometry loaded.returnOutside rows valid s t plan
      loaded.running loaded.image returnAt
  exact ⟨t, execution, frame, returnAt, (congrArg State.status frame.2).trans loaded.running,
    statusEq, memEq⟩

private theorem checked (os : OS) (l : Load os.profile) (s t : State) (es : List Access)
    (loaded : Loaded os l s) (executed : (registered os).run l s es t) :
    let p := publicKey (os := os) l s
    es = callTrace p ∧
      t.readReg64 .x0 = status ∧
      OutcomeAgrees (registered os) p t ∧
      Rejection (registered os) p s t ∧
      Frame (registered os) p s t ∧
      (∀ a ∈ es, Allowed os.profile p a) ∧
      (registered os).abi l s t ∧
      (registered os).effects s t ∧
      es.length ≤ 40 := by
  let p := publicKey (os := os) l s
  obtain ⟨u, fetched, preservedRegisters, ret, running, statusEq, memory⟩ := callExecution os l s loaded
  obtain ⟨rfl, rfl⟩ := run_unique executed fetched
  refine ⟨rfl, statusEq, ?_, ?_, ?_, ?_, ⟨ret, running, preservedRegisters⟩, ?_, ?_⟩
  · change t.mem.read64 p.buffers.output = _ ∧ readState t.mem.read64 p.buffers = _
    rw [memory]
    exact ⟨modified_word p s.mem, modified_state os p loaded.geometry s.mem rfl⟩
  · intro rejected a contained
    change t.mem.read8 a = s.mem.read8 a
    rw [memory]
    exact modified_rejected os p loaded.geometry s.mem a contained rejected
  · refine ⟨?_, ?_⟩
    · intro a
      change t.mem.perm a = s.mem.perm a
      rw [memory]
      exact modified_permission p s.mem a
    · intro a noOutput noState
      change t.mem.read8 a = s.mem.read8 a
      rw [memory]
      exact modified_frame os p loaded.geometry s.mem a noOutput noState
  · intro a member
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
    apply observed_allowed os p loaded.geometry
    exact of_decide_eq_true (List.all_eq_true.mp (route_valid p.state p.request).1 i hi)
  · have effects := congrArg (fun a : State => a.trace) preservedRegisters.2
    exact effects
  · simpa only [callTrace, List.length_map] using (route_valid p.state p.request).2

private theorem slide_preserves (os : OS) : LoadPreserved os.profile := by
  intro l
  rw [l.callIdentity, l.entryIdentity]
  have linked := l.linkedTarget
  bv_omega

private theorem complete (os : OS) : Baseline.Equal (requirements (registered os)) := by
  let m := registered os
  have s : Across m (fun _ _ _ t => m.status t = status) :=
    fun l s es t entry ran => (checked os l s t es entry ran).2.1
  have capacity : Across m (fun _ _ _ t => m.status t ≠ 1) := by
    intro l s' es t entry ran
    rw [s l s' es t entry ran]
    decide +kernel
  have out : Across m (fun l s _ t => OutcomeAgrees m (m.key l s) t) :=
    fun l s es t entry ran => (checked os l s t es entry ran).2.2.1
  have reject : Across m (fun l s _ t => Rejection m (m.key l s) s t) :=
    fun l s es t entry ran => (checked os l s t es entry ran).2.2.2.1
  have commit : Across m (fun l s _ t => OutcomeAgrees m (m.key l s) t ∧ Rejection m (m.key l s) s t) :=
    fun l s es t entry ran => ⟨out l s es t entry ran, reject l s es t entry ran⟩
  have frame : Across m (fun l s _ t => Frame m (m.key l s) s t) :=
    fun l s es t entry ran => (checked os l s t es entry ran).2.2.2.2.1
  have footprint : Across m (fun l s es t => Frame m (m.key l s) s t ∧
      ∀ a ∈ es, Allowed os.profile (m.key l s) a) :=
    fun l s es t entry ran => ⟨frame l s es t entry ran, (checked os l s t es entry ran).2.2.2.2.2.1⟩
  have abi : Across m (fun l s _ t => m.abi l s t) :=
    fun l s es t entry ran => (checked os l s t es entry ran).2.2.2.2.2.2.1
  have effects : Across m (fun _ s _ t => m.effects s t) :=
    fun l s es t entry ran => (checked os l s t es entry ran).2.2.2.2.2.2.2.1
  have executes : (∀ l s, m.entry l s → ∃ es t, m.run l s es t) ∧
      Across m (fun _ _ es _ => es.length ≤ 40) := by
    constructor
    · intro l s entry
      obtain ⟨t, fetched, _⟩ := callExecution os l s entry
      exact ⟨_, t, fetched⟩
    · exact fun l s es t entry ran => (checked os l s t es entry ran).2.2.2.2.2.2.2.2
  have projected : TracePublic m := by
    intro l l' s s' es es' t t' entry entry' ran ran' keys
    calc
      es = callTrace (m.key l s) := (checked os l s t es entry ran).1
      _ = callTrace (m.key l' s') := congrArg callTrace keys
      _ = es' := (checked os l' s' t' es' entry' ran').1.symm
  have publicTiming : TimingPublic m := by
    intro cost l l' s s' es es' t t' entry entry' ran ran' keys
    rw [projected l l' s s' es es' t t' entry entry' ran ran' keys]
  have independence : (requirements m).priorContentsIndependent := by
    intro l l' s s' es es' t t' entry entry' ran ran' p key
    have first := (out l s es t entry ran).1
    have second := (out l' s' es' t' entry' ran').1
    rw [key] at second
    exact first.trans second.symm
  have disclose : Across m (fun l s _ t => OutcomeAgrees m (m.key l s) t ∧ Frame m (m.key l s) s t) :=
    fun l s es t entry ran => ⟨out l s es t entry ran, frame l s es t entry ran⟩
  exact ⟨s, capacity, out, independence, reject, commit, footprint, ⟨footprint, effects⟩,
    ⟨executes, effects⟩, effects, effects, effects, effects, effects, ⟨slide_preserves os, abi⟩,
    ⟨footprint, effects⟩, effects, executes, ⟨executes, effects⟩, disclose, projected, projected,
    publicTiming, disclose, publicTiming, effects, ⟨reject, effects⟩, effects, effects⟩

theorem linux_equal : LinuxExpected := complete .linux
theorem macos_equal : MacosExpected := complete .macos
theorem windows_equal : WindowsExpected := complete .windows

end Quic.RxLimits.ARM64
