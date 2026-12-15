import Proofs.QuicOnCloseRISCV64Entry
import Expected.QuicOnCloseRISCV64World
import Proofs.QuicOnCloseValues

noncomputable section
namespace Quic.OnClose.RVBody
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

open Quic.Lookup.RVBody (viewEq move_into)
open Quic.CloseTimer.RISCV64 (add_immediate run_store_word wordRegs)
open Sail.ConcurrencyInterfaceV1.PreSail
set_option linter.unusedSimpArgs false

variable (c : Call)

theorem originalWord (h : Back c t es) (p : Gated c t s)
    (a : Address) (ok : StableWord c.g.d a) :
    mappedBytes (mapping c.g s) a 8 = mappedBytes (mapping c.g c.g.s) a 8 := by
  refine (view c p.mem _).trans ?_
  apply viewEq
  intro i hi
  let idx := (c.g.physical (atByte a i)).toNat
  have prot : frozen c.g idx := by
    rcases (ok i hi).1 with hit|hit
    · exact .inr ⟨_,hit,rfl⟩
    · exact .inl (c.grants.code _ (by simp) _ hit)
  have eq : c.g.s.mem[idx]? = t.mem[idx]? :=
    (frozenLaunch c idx prot).trans ((lookupKept (child c) h.run).footprint idx prot)
  exact congrArg (fun w => Option.getD w 0) eq.symm

theorem pastReason (s : RAMMachine) (a : Address)
    (ok : ∀ j < 8, ¬ c.g.d.frame.Contains (atByte a j)) :
    mappedBytes (mapping c.g (launchClose c s)) a 8 =
      mappedBytes (mapping c.g (marked c s)) a 8 := by
  refine mappedOther c (phase c (localValue c (marked c s)) 58) c.g.d.base a 1 (low c).1 ?_
  intro i hi j hj eq
  apply ok j hj
  rw [← eq]
  simpa [atByte] using c.grants.loans.localByte (i := 0) (j := i)
    (by change 0 + i < 32;omega)

theorem inputs (n : Node c.g.d) (h : Back c t es) (p : Gated c t s) (yes : c.g.d.active) :
    Arguments c.g.d (fun a => mappedBytes (mapping c.g (launchClose c s)) a 8) := by
  refine arguments c.grants.loans n yes c.grants.values ?_ ?_ ?_
  · intro a ok
    refine (pastReason c s a (fun i hi hit => (ok i hi).2 (.inl hit))).trans ?_
    refine Eq.trans ?_ (originalWord c h p a ok)
    refine mappedOther c (phase c (markReg c (flagReg c s)) 54)
      c.g.d.flagAddr a (mark (c.g.d.flags c.g.d.d.v.answer)) (flagWrite c yes.1) ?_
    intro i hi j hj eq
    apply (ok j hj).2
    rw [← eq]
    exact .inr ⟨yes.1,member (r := c.g.d.changed) (flagsFit c.g.d yes.1).1.1 hi⟩
  · refine (pastReason c s _ (c.grants.loans.quietWord (flagsFit c.g.d yes.1).1)).trans ?_
    exact mappedWrite c (phase c (markReg c (flagReg c s)) 54)
      _ (mark (c.g.d.flags c.g.d.d.v.answer)) (flagWrite c yes.1)
  · change mappedBytes _ c.g.d.d.b.output 8 = 1
    rw [outputEq]
    exact mappedWrite c (phase c (localValue c (marked c s)) 58) _ 1 (low c).1

end Quic.OnClose.RVBody
