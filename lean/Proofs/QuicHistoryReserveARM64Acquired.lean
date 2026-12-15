import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Capacity

namespace Quic.HistoryReserve.ARM64
open Arm64 Registered
open Quic.Baseline (Address Region)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapAlloc.Registered (inside)
open Quic.Put24.Contract (Profile Load)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxRecDepth 28000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t u : State}

theorem computeCapacity {base want order : Nat} (ok : selection c.d.l.resources = some (want,order,base))
    {data : Bytes} (h : At c data 66 s) (regs : Header c s want) :
    ∃ t, Invariant c (.compare (payload (some (blockFor c.d.a base want))) (payloadCapacity want)) data t ∧
      Route c s (capacityEvents c.d.key) t := by
  obtain ⟨state,trailer,old,count,ptr,src,ord⟩ := regs
  have range := headerRange ok
  let v := shift64 1 .LSL (BitVec.ofNat 64 want).toNat
  let a := (set s 9 1).advancePC
  let b := (set a 9 v).advancePC
  let u := (set b 9 (v - 16)).advancePC
  let q := (set u 10 24).advancePC
  let t := (set q 23 (BitVec.ofNat 64 (payloadCapacity want))).advancePC
  have pc0 : s.pc = address c.d.b.entry 66 := h.2
  have p0 : Route c s [cpu c.d.key 66 none] a := by
    refine tick (i := 66) (op := .moveWide .W64 .MOVZ (.gpr 9) 1 0)
      (by decide) pc0 h.1.live h.1.permission.caller (by decide +kernel) ?_ trivial ?_
    · change Event.caller s.pc none = _
      rw [pc0];rfl
    · rfl
  have pc1 : a.pc = address c.d.b.entry 67 := by
    change s.pc+4 = _
    rw [pc0,nextAddress]
  have p1 : Route c a [cpu c.d.key 67 none] b := by
    refine tick (i := 67) (op := .dataProc2 .W64 .LSLV (.gpr 9) (.gpr 9) (.gpr 10))
      (by decide) pc1 h.1.live h.1.permission.caller (by decide +kernel) ?_ trivial ?_
    · change Event.caller a.pc none = _
      rw [pc1];rfl
    · change (set a 9 (shift64 1 .LSL (reg s 10).toNat)).advancePC = _
      rw [ord]
  have pc2 : b.pc = address c.d.b.entry 68 := by
    change a.pc+4 = _
    rw [pc1,nextAddress]
  have p2 : Route c b [cpu c.d.key 68 none] u := by
    refine tick (i := 68) (op := .addSubImm .W64 .SUB (.gpr 9) (.gpr 9) 16 false)
      (by decide) pc2 h.1.live h.1.permission.caller (by decide +kernel) ?_ trivial ?_
    · change Event.caller b.pc none = _
      rw [pc2];rfl
    · change (set b 9 (AddWithCarry64 v (~~~(16#64)) true).1).advancePC = _
      rw [decHeader]
  have pc3 : u.pc = address c.d.b.entry 69 := by
    change b.pc+4 = _
    rw [pc2,nextAddress]
  have p3 : Route c u [cpu c.d.key 69 none] q := by
    refine tick (i := 69) (op := .moveWide .W64 .MOVZ (.gpr 10) 24 0)
      (by decide) pc3 h.1.live h.1.permission.caller (by decide +kernel) ?_ trivial ?_
    · change Event.caller u.pc none = _
      rw [pc3];rfl
    · rfl
  have pc4 : q.pc = address c.d.b.entry 70 := by
    change u.pc+4 = _
    rw [pc3,nextAddress]
  have p4 : Route c q [cpu c.d.key 70 none] t := by
    refine tick (i := 70) (op := .dataProc2 .W64 .UDIV (.gpr 23) (.gpr 9) (.gpr 10))
      (by decide) pc4 h.1.live h.1.permission.caller (by decide +kernel) ?_ trivial ?_
    · change Event.caller q.pc none = _
      rw [pc4];rfl
    · change (set q 23 ((v - 16) / 24)).advancePC = _
      unfold v;rw [capacityFormula range]
  refine ⟨t,⟨⟨h.1.view,h.1.permission,h.1.frame,h.1.live,h.1.sp,h.1.vectors,h.1.platform⟩,
    ?_,state,trailer,old,count,ptr.trans (replyWord ok),rfl,src⟩,p0.cons (p1.cons (p2.cons (p3.cons p4)))⟩
  change q.pc+4 = _
  rw [pc4,nextAddress];rfl

theorem acquiredBlock {base want order : Nat} (ok : selection c.d.l.resources = some (want,order,base))
    (h : Invariant c .allocated ((response c.d.a).after c.d.a.readByte) s) :
    Reaches c s .returned
      (.compare (payload (some (blockFor c.d.a base want))) (payloadCapacity want))
      ((response c.d.a).after c.d.a.readByte) := by
  obtain ⟨q,hq,regs,val,head⟩ := readReply h
  rw [if_neg (by rw [ok];simp)] at hq
  obtain ⟨u,hu,ru,mid⟩ := readHeader ok hq regs val
  obtain ⟨t,ht,last⟩ := computeCapacity ok hu ru
  have pick : c.d.key.pick = some (want,order,base) := (publicSelection c.d.l).trans ok
  have route : Route c s (events os c.d.key .returned) t := by
    unfold events;rw [pick]
    have path := Route.append head (Route.append mid last)
    exact path
  exact finishBlock ht route trivial


end Quic.HistoryReserve.ARM64
