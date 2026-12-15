import Proofs.QuicHistoryReserveARM64Scan
import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Enter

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

theorem advanceCopy {data next : Bytes} {dest cap i : Nat} (it : Iteration c.d dest i data next)
    (h : At c next 80 s) (regs : Registers c s (.copying dest cap i)) :
    ∃ t, Invariant c (.copying dest cap (i+1)) next t ∧
      Route c s [cpu c.d.key 80 none,cpu c.d.key 81 none,cpu c.d.key 82 none,cpu c.d.key 83 none] t := by
  obtain ⟨ready,pc⟩ := h
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,src,dst,n⟩ := regs
  let a := (set s 25 (reg s 25 + 24)).advancePC
  let b := (set a 9 (reg a 9 + 24)).advancePC
  let q := (set b 10 (reg b 10 - 1)).advancePC
  let t := q.setPC (address c.d.b.entry 75)
  have p0 : Route c s [cpu c.d.key 80 none] a := by
    refine tick (i := 80) (op := .addSubImm .W64 .ADD (.gpr 25) (.gpr 25) 24 false)
      (by decide) pc ready.live ready.permission.caller (by decide +kernel) ?_ trivial ?_
    · change Event.caller s.pc none = _
      rw [pc];rfl
    · simp [a,set,reg,HeapAlloc.ARM64.reg,program,Program.evalInst,execInstWithSvc,evalAddSub,
        State.readReg,State.writeReg,addCarry]
  have pa : a.pc = address c.d.b.entry 81 := by
    change s.pc + 4 = _
    rw [pc];unfold address;bv_omega
  have p1 : Route c a [cpu c.d.key 81 none] b := by
    refine tick (i := 81) (op := .addSubImm .W64 .ADD (.gpr 9) (.gpr 9) 24 false)
      (by decide) pa ready.live ready.permission.caller (by decide +kernel) ?_ trivial ?_
    · change Event.caller a.pc none = _
      rw [pa];rfl
    · simp [b,set,reg,HeapAlloc.ARM64.reg,program,Program.evalInst,execInstWithSvc,evalAddSub,
        State.readReg,State.writeReg,addCarry]
  have pb : b.pc = address c.d.b.entry 82 := by
    change a.pc + 4 = _
    rw [pa];unfold address;bv_omega
  have p2 : Route c b [cpu c.d.key 82 none] q := by
    refine tick (i := 82) (op := .addSubImm .W64 .SUB (.gpr 10) (.gpr 10) 1 false)
      (by decide) pb ready.live ready.permission.caller (by decide +kernel) ?_ trivial ?_
    · change Event.caller b.pc none = _
      rw [pb];rfl
    · change (set b 10 (AddWithCarry64 (reg b 10) (~~~(1#64)) true).1).advancePC = _
      rw [subtractOne]
  have pq : q.pc = address c.d.b.entry 83 := by
    change b.pc + 4 = _
    rw [pb];unfold address;bv_omega
  have p3 : Route c q [cpu c.d.key 83 none] t := by
    refine tick (i := 83) (op := .b (-32))
      (by decide) pq ready.live ready.permission.caller (by decide +kernel) ?_ trivial ?_
    · change Event.caller q.pc none = _
      rw [pq];rfl
    · change q.setPC (q.pc + (-32)) = _
      rw [pq,show address c.d.b.entry 83 + (-32) = address c.d.b.entry 75 by unfold address;bv_omega]
  refine ⟨t,⟨⟨ready.view,ready.permission,ready.frame,ready.live,ready.sp,ready.vectors,
    ready.platform⟩,rfl,r₁,r₂,r₃,r₄,r₅,r₆,?_,?_,?_⟩,p0.cons (p1.cons (p2.cons p3))⟩
  · change reg s 25 + 24 = _
    rw [src];simp only [Offset,Nat.mul_add,Nat.mul_one,Nat.add_assoc,BitVec.ofNat_add,BitVec.add_assoc];rfl
  · change reg s 9 + 24 = _
    rw [dst];simp only [Offset,Nat.mul_add,Nat.mul_one,Nat.add_assoc,BitVec.ofNat_add,BitVec.add_assoc];rfl
  · change reg s 10 - 1 = _
    rw [n];exact it.dec

theorem copyRecord {data : Bytes} {dest cap i : Nat}
    (plan : CopyPlan c.d.a data dest) (hi : i < (retained c.d.a).length)
    (h : Invariant c (.copying dest cap i) (progress c.d.a data dest (24 * i)) s) :
    Reaches c s (.move dest i) (.copying dest cap (i+1)) (progress c.d.a data dest (24 * (i+1))) := by
  have it := iteration (d := c.d) plan hi
  obtain ⟨t,ht,rt,front⟩ := enterCopy it h
  obtain ⟨u,hu,back⟩ := advanceCopy it ht rt
  have path : Route c s (events os c.d.key (.move dest i)) u := .append front back
  exact finishBlock hu path trivial


end Quic.HistoryReserve.ARM64
