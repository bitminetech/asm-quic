import Proofs.QuicOnCloseRISCV64Out
import Proofs.QuicOnCloseMemory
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


def bytesAt (s : RAMMachine) : ByteView := fun x => s.mem[(c.g.physical x).toNat]?

def Closed (s t : RAMMachine) := ∀ i,
  (∀ v, Delta c.g.d v → i ≠ (c.g.physical v).toNat) → t.mem[i]? = s.mem[i]?

theorem frozenByte (h : Back c t es) (x : Address) (hit : c.g.d.d.b.ram.Contains x) :
    bytesAt c t x = bytesAt c c.g.s x := by
  let i := (c.g.physical x).toNat
  have prot : frozen c.g i := .inr ⟨x,hit,rfl⟩
  exact ((frozenLaunch c i prot).trans ((lookupKept (child c) h.run).footprint i prot)).symm

theorem initialFrame (h : Back c t es) (p : Gated c t s) (yes : c.g.d.active)
    (x : Address) (hit : c.g.d.d.b.ram.Contains x) (out : ¬ c.g.d.writable x) :
    bytesAt c (launchClose c s) x = bytesAt c c.g.s x := by
  have flag : bytesAt c (marked c s) x = bytesAt c s x := by
    apply patchWord_outside
    intro i hi eq
    have same := c.grants.writeInjective _ (flagWrite c yes.1) x i hi (by
      rw [c.grants.writeLinear _ (flagWrite c yes.1) i hi];exact BitVec.eq_of_toNat_eq eq.symm)
    apply out
    rw [← same]
    exact .inr ⟨yes.1,member (r := c.g.d.changed) (flagsFit c.g.d yes.1).1.1 hi⟩
  have localFrame : bytesAt c (launchClose c s) x = bytesAt c (marked c s) x := by
    apply patchWord_outside
    intro i hi eq
    have same := c.grants.writeInjective _ (low c).1 x i hi (by
      rw [c.grants.writeLinear _ (low c).1 i hi];exact BitVec.eq_of_toNat_eq eq.symm)
    apply out
    rw [← same]
    left
    simpa [atByte] using c.grants.loans.localByte (i := 0) (j := i)
      (by change 0 + i < 32;omega)
  exact localFrame.trans (flag.trans ((show bytesAt c s x = bytesAt c t x by
    unfold bytesAt;rw [p.mem]).trans (frozenByte c h x hit)))

theorem delivered (g : Installation c) (yes : c.g.d.active) (r : Passed c s)
    (args : Arguments c.g.d (fun a => mappedBytes (mapping c.g s) a 8))
    (mem : t.mem = (ConnClose.RISCV64.expectedMemory (placement c) (transition c s)).mem)
    (prev : ∀ x, c.g.d.d.b.ram.Contains x → ¬ c.g.d.writable x → bytesAt c s x = bytesAt c c.g.s x) :
    Closed c s t ∧ Frame c t ∧ Result c.g.d (bytesAt c c.g.s) (bytesAt c t) := by
  obtain ⟨xs,plan,eq⟩ := stores c yes r args g
  have delta : Closed c s t := by
    intro i out
    rw [mem,eq]
    exact deltaFrame c g yes xs plan.permits s i out
  refine ⟨delta,?_,?_,?_⟩
  · intro i out
    exact (delta i (fun v d => out v (d.touched yes))).trans (r.kept.outside i out)
  · unfold bytesAt
    rw [mem,eq]
    exact (writes c g yes).exactBytes c.grants.loans yes plan s
  · intro x hit miss
    obtain ⟨a,b⟩ := c.grants.loans.untouchedRAM yes hit miss
    refine (delta _ ?_).trans (prev _ hit b)
    intro y d eq
    exact a ((g.aliases _ (.inr (.inl hit)) _ (BitVec.eq_of_toNat_eq eq)).symm ▸ d)

end Quic.OnClose.RVBody
