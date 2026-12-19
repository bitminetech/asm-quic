import Proofs.QuicOnLossTimerTimerLink
import Proofs.QuicOnLossTimerSentRing

namespace Quic.OnLossTimer.Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002
open Quic.SetLossTimer.RFC9002.Registered (stackRegion stackDepth returnSlot codeRegions)
open Quic.HeapAlloc.Registered (offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
variable {p : Buffers} {pr : Profile} {l : Load pr} {d : Calls pr} {k : ArmSite} {v : Address} {mem : Bytes}

def timerStack (pr : Profile) (p : Buffers) := stackRegion (timerProfile pr) (p.childSP pr)

theorem timer_slot_size (pr : Profile) : returnSlot (timerProfile pr) = pr.stack := by cases pr <;> rfl

theorem timer_stack (g : Geometry pr p) :
    stackDepth (timerProfile pr) ≤ (p.childSP pr).toNat ∧
    inside (p.scratch pr) (timerStack pr p).base (timerStack pr p).size ∧
    (timerStack pr p).base.toNat + (timerStack pr p).size = (p.fp pr).toNat := by
  have limit : stackDepth (timerProfile pr) + pr.stack ≤ 128 := by cases pr <;> decide
  have child := g.child_nat
  have start := g.fp_nat
  have space := g.below
  have deep : 128 ≤ borrowed pr := by cases pr <;> decide +kernel
  unfold writable at space
  have fit : stackDepth (timerProfile pr) ≤ (p.childSP pr).toNat := by omega
  have small : (BitVec.ofNat 64 (stackDepth (timerProfile pr))).toNat = stackDepth (timerProfile pr) := by
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  have eq : (timerStack pr p).base.toNat = (p.childSP pr).toNat - stackDepth (timerProfile pr) := by
    change (p.childSP pr - BitVec.ofNat 64 (stackDepth (timerProfile pr))).toNat = _
    rw [BitVec.toNat_sub_of_le (by exact show (BitVec.ofNat 64 (stackDepth (timerProfile pr))).toNat ≤ (p.childSP pr).toNat by rwa [small]),small]
  have size : (timerStack pr p).size = stackDepth (timerProfile pr) + pr.stack := by
    unfold timerStack stackRegion
    rw [timer_slot_size]
  unfold inside
  simp only [Buffers.scratch,eq,g.stack_nat,size]
  unfold writable
  omega

theorem timer_below (g : Geometry pr p) (h : (timerStack pr p).Contains v) :
    (p.scratch pr).Contains v ∧ v.toNat < (p.fp pr).toNat := by
  obtain ⟨_,fit,hi⟩ := timer_stack g
  exact ⟨⟨Nat.le_trans fit.1 h.1,Nat.lt_of_lt_of_le h.2 fit.2⟩,Nat.lt_of_lt_of_eq h.2 hi⟩

theorem timer_outside (u : TimerPlacement d k) :
    Outside u.load.base u.load.space u.load.period u.load.ret := by
  let r := timerProfile pr
  let off := BitVec.ofInt 64 (timerSite pr k).offset + PTOPeriod.Linked.callLength r
  have ret : u.load.ret = u.load.base + off := by
    unfold SetLossTimer.RFC9002.Registered.Load.ret Artifact.returnPC Artifact.callPC
      SetLossTimer.RFC9002.Registered.Load.base off r
    rw [u.site,BitVec.add_assoc]
  have diff (x y z : Address) : x + y - (x + z) = y - z := by bv_omega
  have sub (x y : Address) : x + y - x = y := by bv_omega
  unfold Outside SetLossTimer.RFC9002.Registered.Load.space SetLossTimer.RFC9002.Registered.Load.period
  rw [ret,sub,diff,diff]
  unfold off r
  cases k <;> cases pr <;> decide +kernel

end Quic.OnLossTimer.Registered
