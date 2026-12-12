import Proofs.QuicCryptoUnackedRISCV64Safety
import Proofs.QuicCryptoUnackedEqual

noncomputable section
namespace Quic.CryptoUnacked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

theorem frameWork (base : Baseline.Address) (b : Layout) (j i : Nat) (refs : List Bool) :
    (framesTrace base b j i refs).length ≤ 1 + 15 * refs.length := by
  induction refs generalizing i with
  | nil => simp [framesTrace, frameCheck]
  | cons crypto rest ih =>
    have tail := ih (i+1)
    cases crypto <;> simp [framesTrace, frameCheck, kindTrace, offsetTrace, frameTail] <;> omega

theorem recordWork (base : Baseline.Address) (b : Layout) {slots : Nat → Record}
    (well : WellFormed b slots) {j : Nat} (inside : j < b.count) :
    (recordTrace base b j (recordShape b.space (b.record slots j))).length +
      (advanceTrace base b j).length ≤ 103 := by
  let packet := b.record slots j
  change (recordTrace base b j (recordShape b.space packet)).length + _ ≤ _
  have advance : (advanceTrace base b j).length ≤ 5 := by
    unfold advanceTrace
    split <;> simp
  cases live : packet.live
  · simp [recordTrace, recordShape, liveTrace, live] <;> omega
  · by_cases space : packet.space = b.space
    · have limit := well.frameLimit j inside live space
      have bound := frameWork base b j 0 (packet.frames.map fun f => f.kind == 1)
      simp [List.length_map] at bound
      change packet.frames.length ≤ 6 at limit
      simp [recordTrace, recordShape, liveTrace, spaceTrace, countTrace, live, space]
      omega
    · simp [recordTrace, recordShape, liveTrace, spaceTrace, live, space]
      omega

theorem recordsWork (base : Baseline.Address) (b : Layout) {slots : Nat → Record}
    (well : WellFormed b slots) (rest : List Record) {j : Nat}
    (atIndex : (occupied b.head b.count b.capacity slots).drop j = rest) :
    (recordsTrace base b j (rest.map (recordShape b.space))).length ≤ 103 * rest.length := by
  induction rest generalizing j with
  | nil => simp [recordsTrace]
  | cons packet rest ih =>
    have len := congrArg List.length atIndex
    rw [List.length_drop, occupied_length, List.length_cons] at len
    have row : j < b.count := by omega
    have hn : j < (occupied b.head b.count b.capacity slots).length := by rwa [occupied_length]
    rw [List.drop_eq_getElem_cons hn, occupied_get] at atIndex
    obtain ⟨rfl, remaining⟩ := List.cons.inj atIndex
    have first := recordWork base b well row
    have tail := ih remaining
    simp only [List.map_cons, recordsTrace, List.length_append, List.length_cons]
    unfold Layout.record at first
    omega

theorem workFits {l : Load .linuxRV} {s : Guest} (h : Loaded l s) :
    (entireTrace (key l s)).length ≤ workBound s.layout.count := by
  let b := s.layout
  let all := occupied b.head b.count b.capacity s.slots
  have work := recordsWork l.actualEntry b h.wellFormed all List.drop_zero
  rw [occupied_length] at work
  simp [entireTrace, prefixTrace, finishTrace, bodyTrace, key, publicKey, workBound]
  split
  · simp
    omega
  · simp [ringTrace]
    dsimp [b, all] at work
    omega

theorem traceOutside {l : Load .linuxRV} {s : Guest} (h : Loaded l s) {ev : Access}
    (belongs : ev ∈ entireTrace (key l s)) : ev.pc ≠ returnPC l := by
  obtain ⟨width, fit, _, _⟩ := allowedTrace h belongs
  intro eq
  apply h.geometry.2.2.2.2.2
  change (Region.mk l.actualEntry rvImage.length).Contains (returnPC l)
  rw [← eq]
  exact Fits.contains fit width

theorem execute_deterministic {a b c : RAMMachine} {es fs : List Access}
    (left : Executes es a b) (right : Executes fs a c)
    (lend : b.regs.get? .PC = some ret) (rend : c.regs.get? .PC = some ret)
    (loutside : ∀ e ∈ es, e.pc ≠ ret) (routside : ∀ e ∈ fs, e.pc ≠ ret) :
    es = fs ∧ b = c := by
  induction left generalizing c fs with
  | stop =>
    cases right with
    | stop => exact ⟨rfl, rfl⟩
    | next pc _ _ => exact False.elim (routside _ (by simp) (Option.some.inj (pc.symm.trans lend)))
  | next pc step tail ih =>
    cases right with
    | stop => exact False.elim (loutside _ (by simp) (Option.some.inj (pc.symm.trans rend)))
    | next pc' step' tail' =>
      obtain ⟨same, rfl⟩ := EStateM.Result.ok.inj (step.symm.trans step')
      cases Option.some.inj same
      obtain ⟨rfl, rfl⟩ := ih tail' lend rend
        (fun e h => loutside e (List.mem_cons_of_mem _ h))
        (fun e h => routside e (List.mem_cons_of_mem _ h))
      exact ⟨rfl, rfl⟩

theorem allResults : Across registered fun l s es t =>
    es = entireTrace (key l s) ∧ (∃ m, t = {s with machine := m}) ∧ Framed s t.machine ∧
    t.machine.regs.get? .PC = some (returnPC l) ∧ Holds t.machine .x10 0 ∧
    t.machine.mem = (patchWord s.machine (s.physicalAt s.layout.result)
      (expected s.layout s.sent s.slots).toBitVec).mem := by
  intro l s es t h r
  obtain ⟨⟨m, rfl, actual, done⟩, outside⟩ := r
  obtain ⟨w, run, frame, pc, status, memory⟩ := replay h
  obtain ⟨trace, rfl⟩ := execute_deterministic actual run done pc outside (fun _ inside => traceOutside h inside)
  exact ⟨trace, ⟨m, rfl⟩, frame, pc, status, memory⟩

theorem linux_equal : LinuxExpected := by
  apply baseline registered
  · intro l s es t h r
    obtain ⟨_, ⟨m, rfl⟩, frame, _, status, memory⟩ := allResults l s es t h r
    refine ⟨?_, ?_, frame, ?_⟩
    · change (m.regs.get? .x10).getD 0 = 0
      rw [show m.regs.get? .x10 = some 0 from status]
      rfl
    · intro i
      change liveByte s m (address s.layout.result i.val) = _
      have bytes : liveByte s m = liveByte s (patchWord s.machine (s.physicalAt s.layout.result)
        (expected s.layout s.sent s.slots).toBitVec) := by funext a; unfold liveByte; rw [memory]
      rw [bytes]
      exact outputByte h _ _ i
    · intro addr outside _
      change liveByte s m addr = liveByte s s.machine addr
      have bytes : liveByte s m = liveByte s (patchWord s.machine (s.physicalAt s.layout.result)
        (expected s.layout s.sent s.slots).toBitVec) := by funext a; unfold liveByte; rw [memory]
      rw [bytes]
      apply outputOutside h
      intro i hi eq
      apply outside
      rw [eq]
      exact Fits.contains (address_fits _ h.wellFormed.resultValid i 1
        (by decide) (by change i + 1 ≤ 8; omega)) (by decide)
  · intro l s es t h r
    have trace := (allResults l s es t h r).1
    refine ⟨h.borrowed, ?_⟩
    rw [trace]
    exact fun _ inside => allowedTrace h inside
  · intro l s es t h r
    obtain ⟨_, _, frame, pc, _⟩ := allResults l s es t h r
    exact ⟨pc, frame.1⟩
  · intro l s h
    obtain ⟨t, run, _, pc, _⟩ := replay h
    exact ⟨entireTrace (key l s), {s with machine := t}, ⟨t, rfl, run, pc⟩,
      fun _ inside => traceOutside h inside⟩
  · intro l s es t h r
    rw [(allResults l s es t h r).1]
    exact workFits h
  · intro l l' s s' es es' t t' h h' r r' same
    rw [(allResults l s es t h r).1, (allResults l' s' es' t' h' r').1]
    exact congrArg entireTrace same
  · intro l s es t h r
    exact (allResults l s es t h r).2.2.1.1

end Quic.CryptoUnacked.RISCV64
