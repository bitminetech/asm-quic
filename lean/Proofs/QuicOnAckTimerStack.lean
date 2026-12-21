import Proofs.QuicOnAckTimerLink

namespace Quic.OnAck.Registered
open Quic.Baseline (Address Region)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002
open Quic.SetLossTimer.RFC9002.Registered (codeRegions setup stackRegion stackDepth returnSlot Binding)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (readsImage submem subvalid)

set_option maxRecDepth 50000
set_option maxHeartbeats 8000000

variable {pr : Profile} {l : Load pr} {d : Calls pr} {p : Buffers}

variable {v : Address}

structure TimerImage (p : Buffers) (u : TimerPlacement d)
    (read : Address → BitVec 8) (exec : Address → Prop) : Prop where
  areas : ∀ r ∈ codeRegions u.load, r.Valid ∧ r.Disjoint p.state ∧ r.Disjoint (p.scratch pr)
  text : SetLossTimer.RFC9002.Registered.Loaded read exec u.load.base
    (SetLossTimer.RFC9002.Registered.fetchImage (timerProfile pr))
  branches : ∀ e ∈ Artifact.nested (timerProfile pr),
    let pc := Artifact.callPC (timerProfile pr) u.load.slide e
    let r := Region.mk pc (e.call ++ e.continuation).length
    r.Disjoint p.state ∧ r.Disjoint (p.scratch pr) ∧
      SetLossTimer.RFC9002.Registered.Loaded read exec pc (e.call ++ e.continuation)
  callerExec :
    let hdr := setup (timerProfile pr) u.load.site
    let pc := Artifact.callPC (timerProfile pr) u.load.slide u.load.site - BitVec.ofNat 64 hdr.length
    ∀ i < (hdr ++ u.load.site.call ++ u.load.site.continuation).length, exec (pc + BitVec.ofNat 64 i)

def timerStack (pr : Profile) (p : Buffers) := stackRegion (timerProfile pr) (childSP pr p)

theorem timer_slot_size (pr : Profile) : returnSlot (timerProfile pr) = pr.stack := by cases pr <;> rfl

theorem timer_stack (g : Geometry pr p) :
    stackDepth (timerProfile pr) ≤ (childSP pr p).toNat ∧
    inside (p.scratch pr) (timerStack pr p).base (timerStack pr p).size ∧
    (timerStack pr p).base.toNat + (timerStack pr p).size = (p.fp pr).toNat := by
  have borrow := g.loan (n := stackDepth (timerProfile pr)) (by cases pr <;> decide +kernel)
  have eq : timerStack pr p = borrowed pr p (stackDepth (timerProfile pr)) := by
    unfold timerStack stackRegion borrowed
    rw [timer_slot_size]
  rw [eq]
  exact ⟨borrow.space,borrow.span,borrow.limit⟩

theorem timer_below (g : Geometry pr p) (h : (timerStack pr p).Contains v) :
    (p.scratch pr).Contains v ∧ v.toNat < (p.fp pr).toNat := by
  obtain ⟨_,fit,hi⟩ := timer_stack g
  exact ⟨⟨Nat.le_trans fit.1 h.1,Nat.lt_of_lt_of_le h.2 fit.2⟩,Nat.lt_of_lt_of_eq h.2 hi⟩

theorem timer_outside (u : TimerPlacement d) :
    Outside u.load.base u.load.space u.load.period u.load.ret := by
  let r := timerProfile pr
  let off := BitVec.ofInt 64 (timerSite pr).offset + PTOPeriod.Linked.callLength r
  have ret : u.load.ret = u.load.base + off := by
    unfold SetLossTimer.RFC9002.Registered.Load.ret Artifact.returnPC Artifact.callPC
      SetLossTimer.RFC9002.Registered.Load.base off r
    rw [u.site,BitVec.add_assoc]
  have diff (x y z : Address) : x + y - (x + z) = y - z := by bv_omega
  have sub (x y : Address) : x + y - x = y := by bv_omega
  unfold Outside SetLossTimer.RFC9002.Registered.Load.space SetLossTimer.RFC9002.Registered.Load.period
  rw [ret,sub,diff,diff]
  unfold off r
  cases pr <;> decide +kernel

end Quic.OnAck.Registered
