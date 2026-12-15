import Proofs.QuicV2RISCV64Advance

noncomputable section
namespace Quic.V2.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress wireBytes)
open Quic.Put24.Contract (Load)
open Registered (Public)
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}
open Quic.Vget.RISCV64 (Fetched expectedTrace Context available selectedWidth observeAt)

private theorem leafUntil {es : List TraceEvent} (h : Grants g) (path : Fetched g.leaf m es t)
    (inside : InLeaf g.leaf es) : Until g m t := by
  generalize eq : g.leaf = b at path inside
  induction path with
  | done => exact .done _
  | @next s t u e trace obs fetch _ ih =>
    subst b
    have pc := observedPC obs
    have small : (e.1-g.leaf).toNat < 60 := inside _ List.mem_cons_self
    have apart : 186 ≤ (e.1-g.base).toNat := by
      rw [linked h] at small
      bv_omega
    have no : ¬ stop g s := by
      intro eq
      have eq' := Option.some.inj (pc.symm.trans eq)
      rw [eq'] at small
      exact Nat.not_lt.mpr h.away.2 small
    refine .next no ?_ (ih (fun _ h => inside _ (List.mem_cons_of_mem _ h)))
    rw [advanceAt pc]
    simp only [if_neg (show ¬ (e.1-g.base).toNat < 28 by omega),
      if_neg (show ¬ (e.1-g.base).toNat < 156 by omega),if_neg (Nat.not_lt.mpr apart),fetch]

theorem Chain.untilReturn {es : List TraceEvent} (path : Chain g m es t) (h : Grants g) : Until g m t := by
  induction path with
  | done => exact .done _
  | @next s t u off events rw pc lo hi _ step _ ih =>
    refine .next (notStop h pc (by omega)) ?_ ih
    unfold At at pc
    rw [advanceAt pc]
    simp only [offset (i := off) (by omega),if_neg (Nat.not_lt.mpr lo),if_pos hi,step]
  | @invoke c t u events _ base _ path _ _ _ ih =>
    have inside := expectedSites c
    rw [base] at inside path
    exact (leafUntil h path inside).trans ih

theorem beforeBody {pcs : List Address} (h : Grants g) (path : ProloguePath m pcs t)
    (inside : ∀ p ∈ pcs, (p-g.base).toNat < 28) : Until g m t := by
  induction path with
  | done => exact .done _
  | @next s intermediate out pc pcs atPC step _ ih =>
    have small := inside _ List.mem_cons_self
    refine .next ?_ ?_ (ih (fun _ h => inside _ (List.mem_cons_of_mem _ h)))
    · intro eq
      rw [Option.some.inj (atPC.symm.trans eq)] at small
      have := h.away.1
      omega
    · rw [advanceAt atPC]
      simp only [if_pos small,step]

theorem prologueUntil (h : Grants g) : Until g g.s (saved g) := by
  apply beforeBody h (save_chain_equal _ _ _ _ _ h.initialSave).1
  intro p hp
  rcases List.mem_cons.mp hp with eq|hmem
  · subst p; simp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hmem
  have lt := List.mem_range.mp hi
  change (spot g (2+2 * i)-g.base).toNat < 28
  rw [offset (by omega)]
  omega

theorem afterBody (h : Grants g) {i : Nat} (hi : i < 15) (pc : m.regs.get? .PC = some (restorePC g.base i))
    (step : (retireFetched executeRestore).run m = .ok true t) : Until g m t := by
  change At g m (156+2 * i) at pc
  refine .next (notStop h pc (by omega)) ?_ (.done _)
  unfold At at pc
  rw [advanceAt pc]
  simp only [offset (i := 156+2 * i) (by omega),
    if_neg (show ¬ 156+2 * i < 28 by omega),if_neg (show ¬ 156+2 * i < 156 by omega),
    if_pos (show 156+2 * i < 186 by omega),step]

end Quic.V2.RISCV64
