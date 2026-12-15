import Proofs.QuicHistoryReserveDestination
import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Cycle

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

def cmpFlags (a b : Address) : PState := (AddWithCarry64 a (~~~b) true).2

theorem cmpFlag (a b : Address) : ConditionHolds .EQ (cmpFlags a b) = true ↔ a = b := by
  change ((AddWithCarry64 a (~~~b) true).1 == 0#64) = true ↔ _
  have sub : (AddWithCarry64 a (~~~b) true).1 = a - b := by
    simp [AddWithCarry64,BitVec.setWidth_add,BitVec.sub_eq_add_neg,BitVec.neg_eq_not_add]
    ac_rfl
  rw [beq_iff_eq,sub];bv_omega

theorem branchEq {data : Bytes} {j yes no : Nat} (r q : BitVec 5) (o : Address)
    (P : Prop) [Decidable P] (h : At c data j s) (hj : j < words.length) (hj' : j+1 < words.length)
    (dec : instruction j = .addSubShift .W64 .SUBS .xzr (.gpr r) (.gpr q) .LSL 0)
    (branch : instruction (j+1) = .bCond .EQ o)
    (taken : address c.d.b.entry (j+1) + o = address c.d.b.entry yes)
    (fall : j + 2 = no) (eq : reg s r = reg s q ↔ P) :
    let t := (s.setPState (cmpFlags (reg s r) (reg s q))).setPC
      (address c.d.b.entry (if P then yes else no))
    Route c s [cpu c.d.key j none,cpu c.d.key (j+1) none] t ∧
      At c data (if P then yes else no) t := by
  let b := (s.setPState (cmpFlags (reg s r) (reg s q))).advancePC
  have first : Route c s [cpu c.d.key j none] b := by
    refine tick hj h.2 h.1.live h.1.permission.caller dec ?_ trivial ?_
    · change Event.caller s.pc none = _
      rw [h.2];rfl
    · simp [b,program,Program.evalInst,execInstWithSvc,evalAddSub,shiftVal,shift64,State.readReg,
        State.writeReg,cmpFlags,State.writeReg64,reg,HeapAlloc.ARM64.reg]
  have pc : b.pc = address c.d.b.entry (j+1) := by
    change s.pc+4 = _
    rw [h.2];simp only [address,Nat.mul_add,Nat.mul_one,BitVec.ofNat_add,BitVec.add_assoc];rfl
  refine ⟨first.cons (tick hj' pc h.1.live h.1.permission.caller branch ?_ trivial ?_),
    ⟨h.1.view,h.1.permission,h.1.frame,h.1.live,h.1.sp,h.1.vectors,h.1.platform⟩,rfl⟩
  · change Event.caller b.pc none = _
    rw [pc];rfl
  · change (if ConditionHolds .EQ (cmpFlags (reg s r) (reg s q)) then b.setPC (b.pc + o)
      else b.setPC (b.pc+4)) = _
    have other : address c.d.b.entry (j+1) + 4 = address c.d.b.entry no := by
      subst no
      simp only [address,Nat.mul_add,Nat.mul_one,BitVec.ofNat_add];bv_omega
    simp only [cmpFlag,eq,pc,taken,other]
    split <;> rfl


end Quic.HistoryReserve.ARM64
