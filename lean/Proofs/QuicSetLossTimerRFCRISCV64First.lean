import Proofs.RISCV64LinuxRAM
import Expected.QuicSetLossTimerRFCRISCV64First

noncomputable section
namespace Quic.SetLossTimer.RFC9002.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM
open Quic.PTOPeriod (Word Event)
open Quic.Space.RISCV64 (retireSteps observedReg)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private theorem spaceOnly (base pc : Word)
    (h : (pc - spaceEntry base).toNat < 64) : ¬ (pc - base).toNat < 512 := by
  unfold spaceEntry at h
  rw [BitVec.sub_eq_add_neg base] at h
  change (pc - (base + (-5008#64))).toNat < 64 at h
  rw [← BitVec.sub_sub] at h
  rw [BitVec.toNat_sub] at h
  have := (pc - base).isLt
  simp only [BitVec.toNat_neg, BitVec.toNat_ofNat] at h
  omega

private theorem periodOnly (base pc : Word)
    (h : (pc - periodEntry base).toNat < 192) :
    ¬ (pc - base).toNat < 512 ∧ ¬ (pc - spaceEntry base).toNat < 64 := by
  change (pc - (base + (-4608#64))).toNat < 192 at h
  unfold spaceEntry
  rw [BitVec.sub_eq_add_neg base]
  change _ ∧ ¬ (pc - (base + (-5008#64))).toNat < 64
  rw [← BitVec.sub_sub, BitVec.toNat_sub] at h
  rw [← BitVec.sub_sub, BitVec.toNat_sub (pc - base) (-5008#64)]
  have := (pc - base).isLt
  simp only [BitVec.toNat_neg, BitVec.toNat_ofNat] at h ⊢
  omega


variable {base ret : Word} {s t : RAMMachine} {es : List Event}

private theorem active {a : Word} {n : Nat} (outside : n ≤ (ret - a).toNat)
    (small : ((s.regs.get? .PC).getD 0 - a).toNat < n) :
    ¬ s.regs.get? .PC = some ret := by
  intro h
  rw [h] at small
  exact (Nat.not_lt.mpr outside) small

private theorem insideTimer (h : observe base s = some event) :
    ((s.regs.get? .PC).getD 0 - base).toNat < 464 := by
  cases pc : s.regs.get? .PC with
  | none => simp [observe,pc] at h
  | some v =>
    simp only [observe,pc,bind, Option.bind, Option.getD_some] at h ⊢
    split at h
    all_goals first | omega | skip
    split at h
    · rename_i off _ mem
      have bounded : ∀ n ∈ offsets, n < 464 := by
        intro n hmem
        have all : offsets.all (· < 464) = true := by decide +kernel
        exact of_decide_eq_true (List.all_eq_true.mp all n hmem)
      apply bounded
      assumption
    · contradiction

private theorem timerPath (apart : Outside base (spaceEntry base) (periodEntry base) ret)
    (run : Fetched base s es t) : Until base ret s t := by
  induction run with
  | done => exact .done _
  | @next s _ _ _ _ obs step _ _ ih =>
    have h := insideTimer obs
    refine .next (active apart.1 h) ?_ ih
    unfold advance
    simp only [if_pos (show ((s.regs.get? .PC).getD 0 - base).toNat < 512 from by omega), step]

private theorem spaceSteps (apart : Outside base (spaceEntry base) (periodEntry base) ret)
    (run : (retireSteps n).run s = .ok true t)
    (location : ∀ i < n, ((observedReg i s .PC).getD 0 - spaceEntry base).toNat < 64) :
    Until base ret s t := by
  induction n generalizing s with
  | zero =>
    change EStateM.Result.ok true s = EStateM.Result.ok true t at run
    cases run
    exact .done _
  | succ n ih =>
    have h : ((s.regs.get? .PC).getD 0 - spaceEntry base).toNat < 64 := location 0 (by omega)
    simp only [retireSteps, run_bind] at run
    cases step : (retireFetched Quic.Space.RISCV64.executeSite).run s with
    | error => rw [step] at run; contradiction
    | ok result u =>
      rw [step] at run
      cases result with
      | false => simp [run_pure] at run
      | true =>
        refine .next (active apart.2.1 h) ?_ (ih run ?_)
        · unfold advance
          simp only [if_neg (spaceOnly _ _ h), if_pos h, step]
        intro i hi
        have next := location (i+1) (by omega)
        simp only [observedReg,retireSteps,run_bind,step] at next
        exact next

private theorem spacePath (apart : Outside base (spaceEntry base) (periodEntry base) ret)
    {sp : Word} {a b : Quic.Space.RISCV64.State} (run : SpaceRun load a (lossIterationLeafTrace base sp) b) :
    Until base ret a.machine b.machine := by
  apply spaceSteps apart run.1.2.1
  intro i hi
  have member : ∃ e ∈ Quic.Space.RISCV64.events a, e.1 = (observedReg i a.machine .PC).getD 0 := by
    unfold Quic.Space.RISCV64.events
    exact ⟨_, List.mem_map_of_mem (List.mem_range.mpr hi), rfl⟩
  rw [← run.1.2.2.1] at member
  obtain ⟨e, mem, eq⟩ := member
  rw [← eq]
  simp only [lossIterationLeafTrace, Quic.Space.Registered.trace, List.mem_cons, List.not_mem_nil,
    or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp only [spaceEntry] <;> rw [BitVec.add_comm (base - 5008), BitVec.add_sub_cancel] <;> decide

private def InPeriod (address : Word) (trace : List Event) : Prop :=
  ∀ e ∈ trace, (e.1 - address).toNat < 192

private theorem pcAppend : InPeriod a (xs ++ ys) ↔ InPeriod a xs ∧ InPeriod a ys := by
  constructor
  · exact fun h => ⟨fun e m => h e (List.mem_append_left _ m), fun e m => h e (List.mem_append_right _ m)⟩
  · exact fun ⟨p,q⟩ e m => (List.mem_append.mp m).elim (p e) (q e)

private theorem pcCons : InPeriod a (e :: xs) ↔ (e.1 - a).toNat < 192 ∧ InPeriod a xs := by
  simp [InPeriod]

private theorem pcNil : InPeriod a [] := by simp [InPeriod]

private theorem pcChoice {p : Prop} [Decidable p] :
    InPeriod a (if p then xs else ys) ↔ (if p then InPeriod a xs else InPeriod a ys) := by split <;> rfl

open Quic.PTOPeriodUncapped.RISCV64 in
private theorem periodPC (c : FullContext) : InPeriod c.p.base (fullTrace c) := by
  have small (a : Word) {i : Nat} (h : i < 192) : (relativeAddress a i - a).toNat < 192 := by
    unfold relativeAddress
    rw [BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat]
    exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h
  simp (config := {maxSteps := 500000}) (disch := decide) only [fullTrace,varianceTrace,expectedTrace,
    remainingTrace,firstTrace,floorTrace,smoothTrace,routeTrace,delayTrace,successTrace,failTrace,
    shiftTrace,countTrace,pureEvent,List.map_cons,List.map_nil,pcAppend,pcCons,pcNil,pcChoice,
    small,ite_self,true_and,and_true]

private theorem periodObserve (obs : Quic.PTOPeriodUncapped.RISCV64.observeFull a s = some e) :
    (s.regs.get? .PC).getD 0 = e.1 := by
  cases pc : s.regs.get? .PC with
  | none => simp [Quic.PTOPeriodUncapped.RISCV64.observeFull,pc] at obs
  | some v =>
    simp [Quic.PTOPeriodUncapped.RISCV64.observeFull,pc] at obs
    simp only [Option.getD_some]
    split at obs <;> simp only [Option.bind_eq_some_iff,Option.some.injEq] at obs
    all_goals first
      | (obtain ⟨_, _, rfl⟩ := obs; rfl)
      | (subst e; rfl)

private theorem periodPath (apart : Outside base (spaceEntry base) (periodEntry base) ret)
    (run : Quic.PTOPeriodUncapped.RISCV64.FetchedFull (periodEntry base) s es t)
    (loc : InPeriod (periodEntry base) es) : Until base ret s t := by
  induction run with
  | done => exact .done _
  | next obs step _ ih =>
    obtain ⟨h,tail⟩ := pcCons.mp loc
    rw [← periodObserve obs] at h
    have disj := periodOnly _ _ h
    refine .next (active apart.2.2 h) ?_ (ih tail)
    unfold advance
    simp only [if_neg disj.1, if_neg disj.2, step]

theorem LinkedFetched.untilReturn (apart : Outside base (spaceEntry base) (periodEntry base) ret)
    (run : LinkedFetched base s es t) : Until base ret s t := by
  induction run with
  | timer run => exact timerPath apart run
  | space _ _ _ run location =>
    obtain ⟨sp,rfl⟩ := location
    exact spacePath apart run
  | period run location =>
    obtain ⟨c,pc,rfl⟩ := location
    have known := periodPC c
    rw [pc] at known
    exact periodPath apart run.1 known
  | append _ _ first second => exact Prefix.trans first second

end Quic.SetLossTimer.RFC9002.RISCV64
