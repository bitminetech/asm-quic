import Proofs.QuicRxLimitsRISCV64Execution
import Proofs.QuicRxLimitsRISCV64Results
import Proofs.QuicRxLimitsRISCV64Guarantees

set_option maxHeartbeats 4000000
set_option maxRecDepth 18000

noncomputable section
namespace Quic.RxLimits.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load LoadPreserved)
open Baseline

/-- A writable entry word can change inside the protected frame. The write and instruction
fetch grants still apply in the new state, while the entry-snapshot guard for this word fails. -/
theorem protected_frame_allows_mutation {l : Load .linuxRV} {s : Guest} (h : Loaded l s)
    {a : Baseline.Address} (writable : a ∈ writeAddresses s.buffers) :
    ∃ t, ProtectedFrame s.footprint s.machine t ∧ ¬ WordUnchanged s t a ∧
      OrdinaryWordWrite t a (s.physicalAt a) ∧
      ∀ j ∈ sites, InitialFetchGranules s.mapping t (address l.actualEntry j)
        (halfword j) (halfword (j + 2)) := by
  let physical := s.physicalAt a
  let value : BitVec 64 := if s.machine.mem[physical.toNat]? = some 0#8 then 1#64 else 0#64
  let t := patchWord s.machine physical value
  have frame : ProtectedFrame s.footprint s.machine t :=
    frame_patchWord _ _ _ _ (h.writableUnprotected a writable)
  refine ⟨t, frame, ?_, h.dataWrite t frame a writable, h.fetch t frame⟩
  intro unchanged
  have low := unchanged 0 (by decide)
  have patched := patchWord_byte s.machine physical value 0 (by decide)
  simp only [address, BitVec.add_zero] at low
  change t.mem[physical.toNat]? = s.machine.mem[physical.toNat]? at low
  simp only [BitVec.add_zero, Nat.mul_zero, BitVec.ushiftRight_zero] at patched
  change t.mem[physical.toNat]? = some (value.setWidth 8) at patched
  rw [patched] at low
  by_cases wasZero : s.machine.mem[physical.toNat]? = some 0#8
  · simp [value, wasZero] at low
  · exact wasZero (by simpa [value, wasZero] using low.symm)

theorem callExecution (l : Load .linuxRV) (s : Guest) (h : Loaded l s) :
    let p := publicKey l s
    ∃ t, registered.run l s (trace l p) {s with machine := t} ∧
      preserved s {s with machine := t} ∧
      t.regs.get? .PC = some (returnPC l) ∧ Gpr.x10.get t = some status ∧
      t.mem = (modifiedMachine p s).mem ∧ ProtectedFrame s.footprint s.machine t := by
  let p := publicKey l s
  let rows := route p.state p.request
  let t := along l s s.machine rows
  have valid : ∀ i ∈ rows, i ∈ sites :=
    fun i hi => of_decide_eq_true (List.all_eq_true.mp (route_valid p.state p.request).1 i hi)
  obtain ⟨plan, returnAt, statusEq, memory⟩ := closed_plan l s h
  obtain ⟨execution, frame⟩ := plan_exec h rows valid _ _ plan (frame_refl _ _)
    (route_loads_before_stores p.state p.request) (.inl rfl)
  have beforeReturn : ∀ a ∈ trace l p, a.pc ≠ returnPC l := by
    intro a member
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
    exact observed_not_return h i (valid i hi)
  exact ⟨t, ⟨⟨t, rfl, execution, returnAt⟩, beforeReturn⟩, plan_preserved plan valid frame,
    returnAt, statusEq, memory, frame⟩

private theorem checked (l : Load .linuxRV) (s t : Guest) (es : List Access)
    (loaded : Loaded l s) (executed : registered.run l s es t) :
    let p := publicKey l s
    es = trace l p ∧
      registered.status t = status ∧
      OutcomeAgrees registered p t ∧
      Rejection registered p s t ∧
      Frame registered p s t ∧
      (∀ a ∈ es, Allowed .linuxRV p a) ∧
      registered.abi l s t ∧
      registered.effects s t ∧
      es.length ≤ 40 := by
  let p := publicKey l s
  obtain ⟨u, ⟨⟨w, equalGuest, fetched, _⟩, notReturn⟩, saved, ret, statusEq, memory, frame⟩ :=
    callExecution l s loaded
  obtain ⟨⟨v, rfl, actual, actualReturn⟩, actualNotReturn⟩ := executed
  have eqMachine : u = w := congrArg Guest.machine equalGuest
  subst w
  obtain ⟨sameEvents, sameMachine⟩ := Executes.unique actual fetched actualReturn ret actualNotReturn notReturn
  subst es
  subst v
  have byteEq (a : Baseline.Address) : byte {s with machine := u} a = byte (modifiedGuest p s) a := by
    unfold byte
    rw [modified_machine, (modified_projection p s).2, memory]
  have wordEq (a : Baseline.Address) : word {s with machine := u} a = word (modifiedGuest p s) a := by
    unfold word
    simp only [(modified_projection p s).1]
    have writes : byte {s with machine := u} = byte (modifiedGuest p s) := funext byteEq
    rw [writes]
  have statusResult : registered.status {s with machine := u} = status := by
    change (Gpr.x10.get _).getD 0 = status
    rw [statusEq]
    rfl
  refine ⟨rfl, statusResult, ?_, ?_, ?_, ?_, ⟨ret, saved⟩, frame.1, ?_⟩
  · change word {s with machine := u} p.buffers.output = _ ∧
      readState (word {s with machine := u}) p.buffers = _
    rw [show word {s with machine := u} = word (modifiedGuest p s) from funext wordEq]
    exact ⟨modified_word p s loaded.writeLayout,
      modified_state p loaded.geometry s loaded.writeLayout (readState_entry loaded)⟩
  · intro reject a contained
    change byte {s with machine := u} a = byte s a
    rw [byteEq]
    exact modified_rejected p loaded.geometry s loaded.writeLayout a contained reject
  · refine ⟨frame, ?_⟩
    intro a noOutput noState
    change byte {s with machine := u} a = byte s a
    rw [byteEq]
    exact modified_frame p loaded.geometry s loaded.writeLayout a noOutput noState
  · intro a member
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp member
    exact observed_allowed loaded i
      (of_decide_eq_true (List.all_eq_true.mp (route_valid p.state p.request).1 i hi))
  · simpa only [trace, List.length_map] using (route_valid p.state p.request).2

private theorem slide_preserves : LoadPreserved .linuxRV := by
  intro l
  rw [l.callIdentity, l.entryIdentity]
  have linked := l.linkedTarget
  bv_omega

private theorem complete : Baseline.Equal (requirements registered) := by
  let m := registered
  have s : Across m (fun _ _ _ t => m.status t = status) :=
    fun l s es t entry ran => (checked l s t es entry ran).2.1
  have capacity : Across m (fun _ _ _ t => m.status t ≠ 1) := by
    intro l s' es t entry ran
    rw [s l s' es t entry ran]
    decide +kernel
  have out : Across m (fun l s _ t => OutcomeAgrees m (m.key l s) t) :=
    fun l s es t entry ran => (checked l s t es entry ran).2.2.1
  have reject : Across m (fun l s _ t => Rejection m (m.key l s) s t) :=
    fun l s es t entry ran => (checked l s t es entry ran).2.2.2.1
  have commit : Across m (fun l s _ t => OutcomeAgrees m (m.key l s) t ∧ Rejection m (m.key l s) s t) :=
    fun l s es t entry ran => ⟨out l s es t entry ran, reject l s es t entry ran⟩
  have frame : Across m (fun l s _ t => Frame m (m.key l s) s t) :=
    fun l s es t entry ran => (checked l s t es entry ran).2.2.2.2.1
  have footprint : Across m (fun l s es t => Frame m (m.key l s) s t ∧
      ∀ a ∈ es, Allowed .linuxRV (m.key l s) a) :=
    fun l s es t entry ran => ⟨frame l s es t entry ran, (checked l s t es entry ran).2.2.2.2.2.1⟩
  have abi : Across m (fun l s _ t => m.abi l s t) :=
    fun l s es t entry ran => (checked l s t es entry ran).2.2.2.2.2.2.1
  have effects : Across m (fun _ s _ t => m.effects s t) :=
    fun l s es t entry ran => (checked l s t es entry ran).2.2.2.2.2.2.2.1
  have executes : (∀ l s, m.entry l s → ∃ es t, m.run l s es t) ∧
      Across m (fun _ _ es _ => es.length ≤ 40) := by
    constructor
    · intro l s entry
      obtain ⟨t, fetched, _⟩ := callExecution l s entry
      exact ⟨_, {s with machine := t}, fetched⟩
    · exact fun l s es t entry ran => (checked l s t es entry ran).2.2.2.2.2.2.2.2
  have projected : TracePublic m := by
    intro l l' s s' es es' t t' entry entry' ran ran' keys
    calc
      es = trace l (m.key l s) := (checked l s t es entry ran).1
      _ = trace l' (m.key l' s') := trace_public keys (congrArg Public.entry keys)
      _ = es' := (checked l' s' t' es' entry' ran').1.symm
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
    ⟨executes, effects⟩, effects, effects, effects, effects, effects, ⟨slide_preserves, abi⟩,
    ⟨footprint, effects⟩, effects, executes, ⟨executes, effects⟩, disclose, projected, projected,
    publicTiming, disclose, publicTiming, effects, ⟨reject, effects⟩, effects, effects⟩

theorem linux_equal : LinuxExpected := complete

end Quic.RxLimits.RISCV64
