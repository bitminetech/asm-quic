import Proofs.QuicShellSockaddrRISCV64Bytes
import Proofs.RISCV64Resident
import Expected.QuicShellSockaddrRISCV64Baseline
import Proofs.QuicShellSockaddrContract

noncomputable section
namespace Quic.ShellSockaddr.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.Put24.Contract Registered

set_option maxRecDepth 9000
set_option maxHeartbeats 3000000

private theorem observedPC {base s e} (h : observeAt base s = some e) :
    s.regs.get? .PC = some e.1 := by
  cases hp : s.regs.get? .PC with
  | none => simp [observeAt,hp] at h
  | some pc =>
    simp [observeAt,hp] at h
    split at h
    all_goals
      first
      | cases h; rfl
      | cases h1 : s.regs.get? .x10 <;> simp [h1] at h <;> cases h <;> rfl
      | cases h1 : s.regs.get? .x11 <;> simp [h1] at h <;> cases h <;> rfl
      | cases h1 : s.regs.get? .x12 <;> simp [h1] at h <;> cases h <;> rfl

private theorem deterministic {base target : Address} {s t u : RAMMachine} {es fs}
    (left : Fetched base s es t) (right : Fetched base s fs u)
    (lp : t.regs.get? .PC = some target) (rp : u.regs.get? .PC = some target)
    (li : ∀ e ∈ es, e.1 ≠ target) (ri : ∀ e ∈ fs, e.1 ≠ target) :
    es = fs ∧ t = u := by
  induction left generalizing fs u with
  | done =>
    cases right with
    | done => exact ⟨rfl,rfl⟩
    | next obs _ _ =>
      exact False.elim (ri _ (by simp) (Option.some.inj ((observedPC obs).symm.trans lp)))
  | next obs step tail ih =>
    cases right with
    | done => exact False.elim (li _ (by simp) (Option.some.inj ((observedPC obs).symm.trans rp)))
    | next obs' step' tail' =>
      cases obs.symm.trans obs'
      cases step.symm.trans step'
      obtain ⟨eq,h⟩ := ih tail' lp rp (fun e h => li e (List.mem_cons_of_mem _ h))
        (fun e h => ri e (List.mem_cons_of_mem _ h))
      exact ⟨congrArg (List.cons _) eq,h⟩

private theorem planSafe (f : Family) :
    PlanSafe .linuxRV (bytes).length (plan f) := by
  cases f <;> unfold PlanSafe <;> decide +kernel

private theorem concrete (l : Load .linuxRV) (s : Invocation) :
    registered.Trace (key l s) = expectedTrace s.ctx s.family := by
  rcases s with ⟨s, f⟩
  cases f <;> rfl

theorem equal : Quic.Baseline.Equal registered.Requirements := by
  apply Model.sound
  · intro l s h
    refine ⟨h.placement, ?_⟩
    exact h.entry.buffers
  · exact planSafe
  · intro l s h
    obtain ⟨t, run, result, normal⟩ := verified s.ctx s.family h.entry
    have success : registered.result t = some status := by
      exact normal.2.1
    refine ⟨t, ?_, normal.1, success, ⟨result.1, result.2.1⟩, ?_, normal⟩
    · change registered.fetched l s (registered.Trace (key l s)) t
      rw [concrete]
      exact run
    · intro a out len
      exact congrArg (fun x : Option (BitVec 8) => x.getD 0) (result.2.2 a out len)
  · intro l s es fs t u left right
    exact deterministic left.1 right.1 left.2.1 right.2.1
      left.2.2 right.2.2

theorem completed {l : Load .linuxRV} {v : Invocation} {es} {t : RAMMachine}
    (h : Admitted l v) (run : registered.Complete l v es t) :
    NormalReturn v.ctx t ∧ PhysicalResult v.ctx v.family t ∧
    t.mem = (resultMemory v.ctx v.family).mem := by
  have abi : NormalReturn v.ctx t := equal.callingConvention.2 l v es t h run
  have trace : registered.Footprint := equal.memoryBounds
  have events := (trace l v es t h run).2.2.2.trans (concrete l v)
  have early : ∀ e ∈ expectedTrace v.ctx v.family, e.1 ≠ v.ctx.target := events ▸ run.2.2
  obtain ⟨u,fetched,value,ret⟩ := verified v.ctx v.family h.entry
  have eq := (deterministic run.1 fetched abi.1 ret.1 run.2.2 early).2
  have full : Fetched v.ctx.base v.ctx.entry (expectedTrace v.ctx v.family)
      (match v.family with | .ipv4 => finishipv4 v.ctx | .ipv6 => finishipv6 v.ctx) := by
    rcases v with ⟨c,f⟩
    cases f <;> exact fetchedResult h.entry
  have exactState := (deterministic run.1 full abi.1
    (normalResult v.ctx v.family).1 run.2.2 early).2
  refine ⟨abi,eq.symm ▸ value,?_⟩
  rw [exactState]
  exact resultMemEq v.ctx v.family

theorem patchRetains (s : RAMMachine) (p : Address) {n : Nat} (v : BitVec (8*n)) :
    RetainsRAM s (patch s p (n := n) v) :=
  RetainsRAM.patchList s p (List.range n) (fun i => v.extractLsb' (8 * i) 8)

theorem resultRetains (c : Context) (f : Family) : RetainsRAM c.entry (resultMemory c f) := by
  cases f <;> simp only [resultMemory, outputMemory, clearMemory]
  all_goals
    repeat apply RetainsRAM.trans _ (patchRetains _ _ _)
    exact RetainsRAM.refl _

theorem linux_equal : LinuxExpected := equal

#print axioms linux_equal

end Quic.ShellSockaddr.RISCV64
