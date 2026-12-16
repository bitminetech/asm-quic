import Proofs.QuicOnCloseRISCV64Deliver
import Expected.QuicOnCloseRISCV64World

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

theorem linkAtMark (s : RAMMachine) (yes : c.g.d.d.v.answer ≠ 0) :
    mappedBytes (mapping c.g (writeFlag c s)) (c.g.d.base+24) 8 =
      mappedBytes (mapping c.g s) (c.g.d.base+24) 8 := by
  refine mappedOther c (phase c s 54) c.g.d.flagAddr (c.g.d.base+24)
    (mark (c.g.d.flags c.g.d.d.v.answer)) (flagWrite c yes) ?_
  intro i hi j hj eq
  have inside := (flagsFit c.g.d yes).1.sub (member (r := c.g.d.changed) (i := i)
    (flagsFit c.g.d yes).1.1 hi)
  apply c.grants.loans.cleanRAM inside
  change c.g.d.frame.Contains (atByte c.g.d.flagAddr i)
  rw [eq]
  exact c.grants.loans.localByte (i := 24) (j := j) (by change 24 + j < 32;omega)

theorem linkAtCall (h : Back c t es) (p : Gated c t s) (yes : c.g.d.active) :
    mappedBytes (mapping c.g (launchClose c s)) (c.g.d.base+24) 8 = c.g.d.ret := by
  have flag := linkAtMark c (markReg c (flagReg c s)) yes.1
  have prior := (view c p.mem _).trans (savedLink c h)
  refine (mappedOther c (phase c (localValue c (marked c s)) 58) c.g.d.base (c.g.d.base+24)
    1 (low c).1 ?_).trans (flag.trans prior)
  intro i hi j hj bad
  unfold atByte at bad
  have eq : BitVec.ofNat 64 i = 24#64 + BitVec.ofNat 64 j := by bv_omega
  have val := congrArg BitVec.toNat eq
  simp only [BitVec.toNat_add,BitVec.toNat_ofNat] at val
  omega

theorem linkAfter (g : Installation c) (yes : c.g.d.active) (f : Closed c s t) :
    mappedBytes (mapping c.g t) (c.g.d.base+24) 8 =
      mappedBytes (mapping c.g s) (c.g.d.base+24) 8 := by
  apply viewEq
  intro i hi
  apply congrArg (fun x => Option.getD x 0)
  apply f
  intro v hv eq
  have hit : c.g.d.depth.Contains v ∨ c.g.d.d.b.ram.Contains v ∨ c.g.d.input.Contains v := by
    rcases hv.area yes with slot|stack
    · exact .inr (.inl ((slotFit c.g.d yes.1).1.sub slot))
    · exact .inl (c.grants.loans.closeIn.sub stack)
  have same : v = atByte (c.g.d.base+24) i := g.aliases v hit _ (BitVec.eq_of_toNat_eq eq.symm)
  exact c.grants.loans.savedLocal yes (i := 24) (by decide) i hi (same ▸ hv)

theorem maintained (g : Installation c) (yes : c.g.d.active) (r : Passed c s) (f : Closed c s t)
    (frame : Frame c t) (abi : ConnClose.RISCV64.Abi (placement c) (transition c s) t) :
    Kept c t := by
  refine ⟨?_,?_,frame,r.kept.retains.trans abi.1.retains⟩
  · intro x no ra sp
    exact (abi.1.1 x (by simp [scratch,CloseTimer.RISCV64.maintained] at no ⊢;grind)).trans
      (r.kept.regs _ no ra sp)
  · intro i hi
    refine (r.kept.footprint i hi).trans (f i ?_).symm
    intro v hv eq
    exact g.protectedRegion _ (hv.area yes) (eq ▸ hi)

end Quic.OnClose.RVBody
