import Expected.QuicDropSpaceRecordsRISCV64Baseline
import Proofs.QuicDropSpaceRecordsRISCV64LeafPaths

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress)
open Quic.Put24.Contract (Load)
open Registered (Public Input Loan Buffers Loaded Valid Mirrors Fits)
set_option maxRecDepth 50000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}


theorem pcOffset {i : Nat} (hi : i < 246) : (spot g i-g.base).toNat = i := by
  unfold spot relativeAddress
  rw [BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

theorem notStop (h : Grants g) {i : Nat} (pc : At g m i) (hi : i < 246) : ¬ stop g m := by
  intro eq
  have a : spot g i = g.resume := Option.some.inj (pc.symm.trans eq)
  have away := h.away.1
  rw [← a,pcOffset hi] at away
  omega

theorem Chain.untilReturn {es : List TraceEvent} (path : Chain g m es t) (h : Grants g) : Until g m t := by
  induction path with
  | done => exact .done _
  | @next s t u off events rw pc lo hi _ step _ ih =>
    refine .next (notStop h pc (by omega)) ?_ ih
    unfold At at pc
    rw [advanceAt pc]
    simp only [handler,pcOffset (i := off) (by omega),if_neg (Nat.not_lt.mpr lo),if_pos hi,step]
  | append _ _ a b => exact a.trans b
  | record _ _ _ _ _ path => exact path
  | space _ _ _ _ _ path => exact path
  | tidy _ _ _ _ _ _ _ path => exact path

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
      simp only [handler,if_pos small,step]

theorem prologueUntil (h : Grants g) : Until g g.s (saved g) := by
  apply beforeBody h (save_chain_equal _ _ _ _ _ h.initialSave).1
  intro p hp
  rcases List.mem_cons.mp hp with eq|hmem
  · subst p; simp
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hmem
  have lt := List.mem_range.mp hi
  change (spot g (2+2 * i)-g.base).toNat < 28
  rw [pcOffset (by omega)]
  omega

theorem afterBody (h : Grants g) {i : Nat} (hi : i < 15) (pc : m.regs.get? .PC = some (restorePC g.base i))
    (step : (retireFetched executeRestore).run m = .ok true t) : Until g m t := by
  change At g m (216+2 * i) at pc
  refine .next (notStop h pc (by omega)) ?_ (.done _)
  unfold At at pc
  rw [advanceAt pc]
  simp only [handler,pcOffset (i := 216+2 * i) (by omega),
    if_neg (show ¬ 216+2 * i < 28 by omega),if_neg (show ¬ 216+2 * i < 216 by omega),
    if_pos (show 216+2 * i < 246 by omega),step]

end Quic.DropSpaceRecords.RISCV64
