import Expected.QuicConnDeadlineRISCV64
import Proofs.QuicConnDeadlineGeometry
import Proofs.QuicLookupRISCV64First
import Proofs.QuicWakeAtRV
import Proofs.QuicConnDeadlineRISCV64Decode

noncomputable section
namespace Quic.ConnDeadline.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs Agrees)
open Quic.SetLossTimer.RFC9002 (Prefix First)
open Quic.StreamLoss.RVBody (executeBody Site)
set_option maxRecDepth 23000
set_option maxHeartbeats 2200000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}

open Quic.Lookup.RVBody (runSome)

abbrev Until (c : Call) := Prefix (advance c.g.d) (fun s => s.regs.get? .PC = some c.g.d.ret)

open Quic.WakeAt.RISCV64 (retireSteps observedReg executeSite events updates)

theorem wakeEqual : Quic.Baseline.Equal wake.Requirements := WakeAt.RISCV64.linux_equal

theorem childPath (c : Call) (n : Nat)
    (ran : (retireSteps n).run s = .ok true t)
    (fetches : ∀ i, i < n → c.g.d.child.Contains ((observedReg i s .PC).getD 0)) :
    Until c s t := by
  induction n generalizing s with
  | zero =>
    change EStateM.Result.ok true s = _ at ran
    cases ran
    exact .done _
  | succ n ih =>
    have target : c.g.d.target = 0x4c290 := by
      rw [← c.g.d.dest 0,(c.g.d.ch 0).entryIdentity,c.g.d.callee,
        (c.g.d.ch 0).elfFixed (by simp)]
      rfl
    have loc : c.g.d.child.Contains ((s.regs.get? .PC).getD 0) := fetches 0 (by omega)
    cases pc : s.regs.get? .PC with
    | none =>
      rw [pc] at loc
      have bad : c.g.d.target.toNat ≤ 0 := loc.1
      rw [target] at bad
      contradiction
    | some v =>
      rw [pc] at loc
      change c.g.d.child.Contains v at loc
      have outside : ¬ (c.g.d.entry.toNat ≤ v.toNat ∧ v.toNat < c.g.d.entry.toNat+172) :=
        fun hit => c.grants.loans.distinct _ hit loc
      rw [retireSteps,run_bind] at ran
      cases step : (retireFetched executeSite).run s with
      | error e z => rw [step] at ran;cases ran
      | ok did z =>
        rw [step] at ran
        cases did with
        | false => cases ran
        | true =>
          refine .next (fun eq => c.grants.loans.ret.2 ((Option.some.inj (pc.symm.trans eq)) ▸ loc)) ?_
            (ih (s := z) ran ?_)
          · simp only [advance,pc,runSome,if_neg outside,step]
          · intro i hi
            have later := fetches (i+1) (by omega)
            simp only [observedReg,retireSteps,run_bind,step,if_true] at later
            exact later

theorem wakePath {j : Fin 8} {time prior : Address} {a b : WakeAt.RISCV64.State}
    (inv : Invocation wake c.g.d j time prior a b) : Until c a.machine b.machine := by
  apply childPath c (if updates a then 6 else 5) inv.run.2.1
  intro i hi
  have observed : c.g.d.events .linuxRV j time prior = events a := inv.run.2.2.1
  have h := c.grants.loans.tracePC j time prior
  rw [observed] at h
  exact h _ (List.mem_map_of_mem (List.mem_range.mpr hi))

theorem Route.first (run : Route c s es t) : Until c s t := by
  induction run with
  | done => exact .done _
  | @one s t i off pc step _ _ =>
    have bounds : (Linked.offsets .linuxRV).all (fun j => decide (j < 172)) = true := by decide +kernel
    have bound := of_decide_eq_true (List.all_eq_true.mp bounds i off)
    have valid := (c.grants.loans.text c.g.d.code (by simp [Data.texts])).1
    have size : c.g.d.code.size = 172 := rfl
    have hit := member valid (i := i) (by omega)
    let v := atByte c.g.d.entry i
    change c.g.d.code.Contains v at hit
    have inBody : c.g.d.entry.toNat ≤ v.toNat ∧ v.toNat < c.g.d.entry.toNat + 172 := by
      change c.g.d.entry.toNat + 172 ≤ 2^64 at valid
      unfold v
      rw [disp (by omega)]
      omega
    change s.regs.get? .PC = some v at pc
    refine .next (fun eq => c.grants.loans.ret.1 ((Option.some.inj (pc.symm.trans eq)) ▸ hit)) ?_ (.done _)
    simp only [advance,pc,runSome,if_pos inBody,step]
  | child inv => exact wakePath inv
  | append _ _ left right => exact left.trans right

theorem Route.cons {e : Obs} {xs} (a : Route c s [e] t) (b : Route c t xs u) :
    Route c s (e :: xs) u := .append a b

end Quic.ConnDeadline.RVBody
