import Proofs.RISCV64ResidentWord
import Proofs.QuicAssignIDsRISCV64Safety
import Proofs.QuicAssignIDsEqual

noncomputable section
namespace Quic.AssignIDs.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 10000
set_option maxHeartbeats 2500000

def canonicalTrace (k : Public) : List Access :=
  setupTrace k.entry k.layout ++ loopTrace k.entry k.layout (k.peerLimit-k.localCount) k.links

theorem domain (l : Load .linuxRV) (s : Guest) :
    Domains (key l s) (slotFlags s.input) := by
  constructor
  · intro row hr
    exact readRow _ hr (by simp)
  · intro row hr
    exact readRow _ hr (by simp)
  · intro slot hr
    exact writePending _ hr

theorem initialFlagImage {s : Guest} {m : RAMMachine} (xs : List Stream)
    (agrees : listImage s.layout (liveWord s m) xs) :
    ScanImage s m (xs.map fun s => (s.slot, s.id.isNone)) := by
  induction xs with
  | nil => trivial
  | cons row rest ih =>
    rcases agrees with ⟨wid, wnext, tail⟩
    refine ⟨?_, ?_, ih tail⟩
    · rw [wid]
      cases hid : row.id with
      | none => simp [initialID, hid]
      | some id =>
        have bound := id.isLt
        have diff : BitVec.ofNat 64 id.val ≠ noID := by
          intro eq
          have hn := congrArg BitVec.toNat eq
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show id.val < 2^64 by omega)] at hn
          change id.val = 18446744073709551615 at hn
          omega
        simp [initialID, hid, diff]
    · rw [wnext]
      cases rest <;> rfl

theorem slotTable {b : Layout} {input : Input} (wf : WellFormed b input) :
    ∀ row ∈ slotFlags input, row.1 < b.streamCount := by
  intro row hr
  obtain ⟨stream, hs, rfl⟩ := List.mem_map.mp hr
  exact wf.slots stream hs

theorem slotNodup {input : Input} (valid : Valid input) : ((slotFlags input).map Prod.fst).Nodup := by
  simpa [slotFlags, List.map_map, Function.comp_def] using valid.2.2

theorem initialLoopMemory {l : Load .linuxRV} {s : Guest} (h : Loaded l s) :
    LoopMemory s s.machine (slotFlags s.input) := by
  refine ⟨?_, initialFlagImage s.input.newestFirst h.layout.linkedWords⟩
  change word s (address s.layout.conn headOffset) = _
  rw [h.layout.firstWord]
  unfold headWord slotFlags
  cases s.input.newestFirst <;> rfl

theorem canonicalAllowed {l : Load .linuxRV} {s : Guest} (h : Loaded l s) {ev : Access}
    (belongs : ev ∈ canonicalTrace (key l s)) :
    Allowed .linuxRV (key l s) ev := by
  rcases List.mem_append.mp belongs with front | tail
  · exact setupAllowed h ev front
  · exact loopAllowed h _ _ (domain l s) tail

theorem canonicalOutside {l : Load .linuxRV} {s : Guest} (h : Loaded l s) {ev : Access}
    (belongs : ev ∈ canonicalTrace (key l s)) : ev.pc ≠ returnPC l := by
  obtain ⟨width, fit, _, _⟩ := canonicalAllowed h belongs
  intro eq
  apply h.geometry.resume
  change (codeRegion .linuxRV (key l s)).Contains (returnPC l)
  rw [← eq]
  change l.actualEntry.toNat ≤ ev.pc.toNat ∧ ev.pc.toNat < l.actualEntry.toNat + 90
  exact ⟨fit.1, by have hf := fit.2; change ev.pc.toNat + ev.fetchWidth ≤ l.actualEntry.toNat + 90 at hf; omega⟩

theorem replay {l : Load .linuxRV} {s : Guest} (h : Loaded l s) :
    ∃ t, Executes (canonicalTrace (key l s)) s.machine t ∧
      ResidentFrame s.footprint s.machine t ∧
      t.regs.get? .PC = some (returnPC l) ∧ t.regs.get? .x10 = some 0 ∧
      t.mem = (assignSlots s (requestedSlots s.input) s.input.opened s.machine).mem := by
  obtain ⟨a, wa, pa, fa, ma, regs⟩ := setup h
  let credit := s.input.peerLimit.val - s.input.opened
  have openedBound := h.wellFormed.valid.2.1
  have ec : s.input.opened + credit = s.input.peerLimit.val := by unfold credit; omega
  obtain ⟨t, wt, ft, pt, status, memory⟩ := runLoop h a s.input.opened credit (slotFlags s.input) ec
    (slotNodup h.wellFormed.valid) (slotTable h.wellFormed) (domain l s) fa pa regs
    ((initialLoopMemory h).ofMem ma)
  exact ⟨t, append wa wt, ft, pt, status, memory.trans (assignSlots_mem ma _ _)⟩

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
    es = canonicalTrace (key l s) ∧
    (∃ m, t = {s with machine := m}) ∧
    ResidentFrame s.footprint s.machine t.machine ∧
    t.machine.regs.get? .PC = some (returnPC l) ∧
    t.machine.regs.get? .x10 = some 0 ∧
    t.machine.mem = (assignSlots s (requestedSlots s.input) s.input.opened s.machine).mem := by
  intro l s es t h r
  obtain ⟨⟨m, rfl, run, done⟩, outside⟩ := r
  obtain ⟨n, walk, frame, pc, status, memory⟩ := replay h
  obtain ⟨trace, rfl⟩ := execute_deterministic run walk done pc outside (fun _ hr => canonicalOutside h hr)
  exact ⟨trace, ⟨_, rfl⟩, frame, pc, status, memory⟩

theorem linux_equal : LinuxExpected := by
  apply baseline registered
  · intro l s es t h r
    obtain ⟨_, ⟨m, rfl⟩, frame, _, status, memory⟩ := allResults l s es t h r
    refine ⟨?_, ?_, ?_⟩
    · change (m.regs.get? .x10).getD 0 = 0
      rw [status]
      rfl
    · constructor
      · change liveWord s m s.layout.openedWord = _
        rw [liveWord_mem memory, assignCount h _ _ _ h.layout.countWord, opened_count,
          ← List.length_map (f := Assignment.slot), plannedSlots]
        rfl
      · intro assignment member
        change liveWord s m (s.layout.idWord assignment.slot) = _
        rw [liveWord_mem memory]
        exact exactID h _ assignment member
    · constructor
      · exact frame
      · intro addr outside
        change liveByte s m addr = liveByte s s.machine addr
        unfold liveByte
        rw [memory]
        exact exactFrame h _ _ outside
  · intro l s es t h r
    refine ⟨h.borrowed, ?_⟩
    rw [(allResults l s es t h r).1]
    exact fun _ member => canonicalAllowed h member
  · intro l s es t h r
    obtain ⟨_, _, frame, pc, _, _⟩ := allResults l s es t h r
    exact ⟨pc, frame.1⟩
  · intro l s h
    obtain ⟨t, run, _, pc, _, _⟩ := replay h
    exact ⟨canonicalTrace (key l s), {s with machine := t}, ⟨t, rfl, run, pc⟩,
      fun _ hr => canonicalOutside h hr⟩
  · intro l s es t h r
    rw [(allResults l s es t h r).1]
    exact workFits _ _ _ _ (slotNodup h.wellFormed.valid)
  · intro l l' s s' es es' t t' h h' r r' same
    rw [(allResults l s es t h r).1, (allResults l' s' es' t' h' r').1]
    exact congrArg canonicalTrace same
  · intro l s es t h r
    obtain ⟨_, _, frame, _, _, _⟩ := allResults l s es t h r
    exact frame.1

end Quic.AssignIDs.RISCV64
