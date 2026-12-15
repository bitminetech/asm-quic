import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Descriptor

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

local instance (a : Input) : Decidable (pressure a) := by unfold pressure;infer_instance

theorem checkRoom (h : Invariant c .bounded c.d.a.readByte s) :
    ∃ t, At c c.d.a.readByte (if ¬ pressure c.d.a then 93 else 24) t ∧
      Registers c t .pressure ∧ Route c s (events os c.d.key .trailer) t := by
  obtain ⟨a,ha,ra,first⟩ := pointers h
  obtain ⟨b,hb,regs,read⟩ := readDescriptor ha ra
  obtain ⟨state,slots,ptr,old,cap,len,conn,sent⟩ := regs
  let q := (set b 11 (reg b 23 - reg b 24)).advancePC
  have diff (x y : Address) : (AddWithCarry64 x (~~~y) true).1 = x - y := by
    simp [AddWithCarry64,BitVec.setWidth_add,BitVec.sub_eq_add_neg,BitVec.neg_eq_not_add]
    ac_rfl
  have sub : Route c b [cpu c.d.key 21 none] q := by
    refine tick (i := 21) (op := .addSubShift .W64 .SUB (.gpr 11) (.gpr 23) (.gpr 24) .LSL 0)
      (by decide) hb.2 hb.1.live hb.1.permission.caller (by decide +kernel) ?_ trivial ?_
    · change Event.caller b.pc none = _
      rw [hb.2];rfl
    · simp [q,set,reg,HeapAlloc.ARM64.reg,program,Program.evalInst,execInstWithSvc,evalAddSub,
        State.readReg,State.writeReg,diff,shiftVal,shift64]
  have hq : At c c.d.a.readByte 22 q := by
    refine ⟨⟨hb.1.view,hb.1.permission,hb.1.frame,hb.1.live,hb.1.sp,hb.1.vectors,hb.1.platform⟩,?_⟩
    change b.pc+4 = _;rw [hb.2,nextAddress]
  obtain ⟨last,ht⟩ := branchCond (yes := 93) (no := 24) .LS 19 11 280 (¬ pressure c.d.a) hq
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by unfold address;bv_omega) rfl (by
      rw [lowerSame]
      change (reg b 19).toNat ≤ (reg b 23 - reg b 24).toNat ↔ _
      rw [slots,cap,len];exact pressureTest c.d (slotLimit c.data))
  have path := Route.append first (Route.append read (sub.cons last))
  exact ⟨_,ht,⟨state,slots,ptr,old,cap,len,conn,sent⟩,path⟩

theorem room (fits : ¬ pressure c.d.a)
    (h : Invariant c .bounded c.d.a.readByte s) :
    Reaches c s .trailer .success c.d.a.readByte := by
  obtain ⟨t,ht,_,path⟩ := checkRoom h
  rw [if_pos fits] at ht
  exact finishBlock ⟨ht.1,ht.2,trivial⟩ path trivial

theorem full (tight : pressure c.d.a)
    (h : Invariant c .bounded c.d.a.readByte s) :
    Reaches c s .trailer .pressure c.d.a.readByte := by
  obtain ⟨t,ht,rt,path⟩ := checkRoom h
  rw [if_neg (fun no => no tight)] at ht
  exact finishBlock ⟨ht.1,ht.2,rt⟩ path trivial

end Quic.HistoryReserve.ARM64
