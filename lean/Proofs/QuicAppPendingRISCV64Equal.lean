import Proofs.QuicAppPendingRISCV64PairedSites

noncomputable section
namespace Quic.AppPending.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.AppPending.Baseline (datum publicReads assemble)
open Quic.Expected.AppPending.Baseline hiding address
open Quic.Expected.AppPending.RISCV64 (Machine bytes mapping key Entry Executes registered observed LinuxExpected)
open Quic.Put24.Contract (Load)

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

private theorem trimByte (b : BitVec 8) : (b.zeroExtend 64).setWidth 8 = b := by
  bv_decide

private theorem sameOffset {base : Address} {i j : Nat} (left : i ∈ sites) (right : j ∈ sites)
    (eq : address base i = address base j) : i = j := by
  have bound : sites.all (fun n => decide (n < 272)) = true := by decide +kernel
  have hi : i < 272 := of_decide_eq_true (List.all_eq_true.mp bound i left)
  have hj : j < 272 := of_decide_eq_true (List.all_eq_true.mp bound j right)
  have same := congrArg (fun x : Address => (x - base).toNat) eq
  simp only [address, BitVec.add_comm base, BitVec.add_sub_cancel, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show i < 2^64 by omega), Nat.mod_eq_of_lt (show j < 2^64 by omega)] at same
  exact same

private theorem pairedPC {base stop : Address} {s t : RAMMachine}
    (paired : PairLocation base stop s t) : s.regs.get? .PC = t.regs.get? .PC := by
  rcases paired with ⟨left, right⟩ | ⟨_, _, left, right, _⟩ <;> exact left.trans right.symm

private theorem pairedPaths {base stop : Address} {ml mr : ReadPolicy}
    {s t f g : RAMMachine} {n m : Nat}
    (left : ExactSteps ml base n s f) (right : ExactSteps mr base m t g)
    (finishL : f.regs.get? .PC = some stop) (finishR : g.regs.get? .PC = some stop)
    (linkL : s.regs.get? .x1 = some stop) (linkR : t.regs.get? .x1 = some stop)
    (paired : PairLocation base stop s t) (borrow : PairRead ml mr)
    (outside : ∀ off ∈ sites, address base off ≠ stop) :
    ∃ es, Executes base stop es s f ∧ Executes base stop es t g := by
  induction left generalizing t g m with
  | done =>
    cases right with
    | done => exact ⟨[], .done _ finishL, .done _ finishR⟩
    | next site pc =>
      exact (outside _ site (Option.some.inj (pc.symm.trans ((pairedPC paired).symm.trans finishL)))).elim
  | @next s q f n off site pc fetched _ _ read result tail ih =>
    cases right with
    | done =>
      exact (outside _ site (Option.some.inj (pc.symm.trans ((pairedPC paired).trans finishR)))).elim
    | @next t r g m j site' pc' fetched' _ _ read' result' tail' =>
      have eq := sameOffset site site' (Option.some.inj (pc.symm.trans ((pairedPC paired).trans pc')))
      subst j
      have keep : SameLive off s t := by
        rcases paired with ⟨returned, _⟩ | ⟨k, mem, atK, _, live⟩
        · exact (outside _ site (Option.some.inj (pc.symm.trans returned))).elim
        · have eq := sameOffset site mem (Option.some.inj (pc.symm.trans atK))
          subst k
          exact live
      obtain ⟨same, next⟩ := pairedSite site ml mr base stop s t q r pc pc' linkL linkR keep borrow
        read read' result result'
      obtain ⟨es, ran, ran'⟩ := ih tail' finishL finishR (result.linkKept.trans linkL)
        (result'.linkKept.trans linkR) next
      refine ⟨observed base off s :: es, .step site pc (outside _ site) fetched ran, ?_⟩
      rw [same]
      exact .step site' pc' (outside _ site') fetched' ran'

private theorem registered_pair_read {l l' : Load .linuxRV} {a a' : Arguments}
    {slots slots' : List Address} {s t : Machine}
    (same : key l a slots s = key l' a' slots' t) :
    PairRead (readPolicy l a slots s) (readPolicy l' a' slots' t) := by
  have agreement := publicReads same
  have noStack : (Quic.Put24.Contract.Profile.linuxRV).stack ≠ 8 := by decide
  have plan : readPlan .linuxRV (key l a slots s) =
      [(a.offset, 8), (a.selector, 8)] ++ stateReadPlan (key l a slots s) := by
    simp only [readPlan, noStack, if_false, List.append_nil]
    rfl
  constructor
  · intro addr seen
    change (addr, 8) ∈ readPlan .linuxRV (key l a slots s) at seen
    have equal := agreement (addr, 8) (plan ▸ seen)
    simpa only [readPolicy, read64_bytes, datum, Prod.snd, Prod.fst, Nat.reduceEqDiff,
      if_false] using equal
  · intro addr seen
    change (addr, 1) ∈ readPlan .linuxRV (key l a slots s) at seen
    have equal := agreement (addr, 1) (plan ▸ seen)
    simp only [datum, if_true] at equal
    have low := congrArg (fun word : Address => word.setWidth 8) equal
    change ((bytes s addr).zeroExtend 64).setWidth 8 = ((bytes t addr).zeroExtend 64).setWidth 8 at low
    simp only [trimByte] at low
    exact low

private theorem entryLive {l l' : Load .linuxRV} {a : Arguments} {slots slots' : List Address}
    {s t : Machine} (e : Entry l a slots s) (e' : Entry l' a slots' t)
    (returns : returnPC l' = returnPC l) : SameLive 0 s.cpu t.cpu := by
  intro reg live
  simp only [liveRegisters, List.mem_cons, List.not_mem_nil, or_false] at live
  rcases live with rfl | rfl | rfl | rfl | rfl
  · exact ⟨_, e.link, returns ▸ e'.link⟩
  · exact ⟨_, e.arguments.1, e'.arguments.1⟩
  · exact ⟨_, e.arguments.2.1, e'.arguments.2.1⟩
  · exact ⟨_, e.arguments.2.2.1, e'.arguments.2.2.1⟩
  · exact ⟨_, e.arguments.2.2.2, e'.arguments.2.2.2⟩

theorem registered_trace : TracePublic registered := by
  intro l a slots s es sAfter l' a' slots' t es' tAfter e e' run run' same
  have args := congrArg Public.args same
  change a = a' at args
  subst a'
  have base := congrArg Public.entry same
  have returns := congrArg Public.returnPC same
  change l.actualEntry = l'.actualEntry at base
  change returnPC l = returnPC l' at returns
  obtain ⟨_, sFinal, exec, _, abi, _, _, _, _, n, path⟩ := registered_execution e
  obtain ⟨_, tFinal, exec', _, abi', _, _, _, _, m, path'⟩ := registered_execution e'
  have start : PairLocation l.actualEntry (returnPC l) s.cpu t.cpu := by
    refine .inr ⟨0, by decide, ?_, ?_, entryLive e e' returns.symm⟩
    · simpa [address] using e.pc
    · simpa [address, base] using e'.pc
  have pathR : ExactSteps (readPolicy l' a slots' t) l.actualEntry m t.cpu tFinal.cpu := by
    rw [base]
    exact path'
  have finishR : tFinal.cpu.regs.get? .PC = some (returnPC l) := by
    rw [returns]
    exact abi'.1
  have linkR : t.cpu.regs.get? .x1 = some (returnPC l) := by
    rw [returns]
    exact e'.link
  obtain ⟨trace, ran, ran'⟩ := pairedPaths path pathR abi.1 finishR e.link linkR start
    (registered_pair_read same) (entryOutside e)
  rw [base, returns] at ran'
  exact (uniqueExecution run.2 ran).1.trans (uniqueExecution run'.2 ran').1.symm

theorem linux_equal : LinuxExpected :=
  assemble registered (fun _ _ _ _ e => by
    obtain ⟨es, t, ran, _⟩ := registered_execution e
    exact ⟨es, t, ran⟩)
    (fun _ _ _ _ _ _ e ran => registered_outcome e ran)
    (fun _ _ _ _ _ _ e ran => registered_scope e ran)
    registered_independence registered_trace

end Quic.AppPending.RISCV64
