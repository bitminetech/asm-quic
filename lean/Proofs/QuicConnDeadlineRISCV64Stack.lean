import Proofs.QuicConnDeadlineRISCV64Series
import Proofs.QuicConnDeadlineGrants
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
set_option maxHeartbeats 4800000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}


variable (c)

theorem localFit {i n : Nat} (hi : i+n ≤ 48) (pos : 0 < n := by decide) :
    inside c.g.d.frame (atByte c.g.d.base i) n := by
  have h : c.g.d.frame.size = 48 := by rfl
  exact (portion c.grants.loans.frameIn.1 (i := i) (n := n) (by rwa [h]) pos).2

theorem permitted {i : Nat} (hi : i+8 ≤ 48) (j : Nat) (hj : j < 8) :
    c.g.d.frame.Contains (atByte (atByte c.g.d.base i) j) := by
  have h := internal c.grants.loans.frameIn.1 (localFit c hi)
  exact h.sub (member h.1 hj)

def spill (m : RAMMachine) (i : Nat) (v : Address) := patchWord m (c.g.physical (atByte c.g.d.base i)) v
def peek (m : RAMMachine) (j : Nat) := mappedBytes (mapping c.g m) (atByte c.g.d.base j) 8

theorem peekSelf (m : RAMMachine) (v : Address) (i : Nat)
    (hi : i+8 ≤ 48) (ai : i%8 = 0) :
    peek c (spill c m i v) i = v :=
  mappedWrite c m _ _ (stack c hi ai).1

theorem peekOther (m : RAMMachine) (v : Address) (i j : Nat)
    (hi : i+8 ≤ 48) (hj : j+8 ≤ 48) (ai : i%8 = 0) (sep : i+8 ≤ j ∨ j+8 ≤ i) :
    peek c (spill c m i v) j = peek c m j := by
  have ht : c.g.d.base.toNat + 48 < 2^64 := by
    have h := c.grants.loans.stack
    exact h
  apply mappedOther c m _ _ _ (stack c hi ai).1
  intro x hx y hy eq
  unfold atByte at eq
  rw [BitVec.add_assoc,← BitVec.ofNat_add,BitVec.add_assoc,← BitVec.ofNat_add] at eq
  have same : (atByte c.g.d.base (i+x)).toNat = (atByte c.g.d.base (j+y)).toNat :=
    congrArg BitVec.toNat eq
  rw [disp (by omega),disp (by omega)] at same
  omega

theorem wakeOther (m : RAMMachine) (v : Address) (i : Nat)
    (hi : i+8 ≤ 48) (ai : i%8 = 0) :
    mappedBytes (mapping c.g (spill c m i v)) c.g.d.wake 8 = mappedBytes (mapping c.g m) c.g.d.wake 8 := by
  apply mappedOther c m _ _ _ (stack c hi ai).1
  intro x hx y hy eq
  exact c.grants.loans.output c.g.d.stack (by simp [Data.inputs]) _
    (member c.grants.loans.wake hy) (eq ▸ c.grants.loans.frameIn.sub (permitted c hi x hx))

theorem spillKept (k : Kept c s) (i : Nat) (v : Address) (hi : i+8 ≤ 48) (ai : i%8 = 0) :
    Kept c (spill c s i v) :=
  k.patch _ _ (stack c hi ai).1 (fun x hx => .inl (permitted c hi x hx))

theorem spillInit (k : initialized c s) (i : Nat) (v : Address) (hi : i+8 ≤ 48) (ai : i%8 = 0) :
    initialized c (spill c s i v) := by
  intro b hb
  unfold spill
  rw [patchWord_outside]
  · exact k b hb
  · intro j hj eq
    apply separate c b hb
    refine .inr ⟨_,permitted c hi j hj,?_⟩
    rw [c.grants.writeLinear _ (stack c hi ai).1 j hj]
    exact eq

end Quic.ConnDeadline.RVBody
