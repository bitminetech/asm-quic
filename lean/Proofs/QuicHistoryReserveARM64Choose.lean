import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Compare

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

variable {data : Bytes} {dest cap : Nat}

theorem compareBlock (plan : CopyPlan c.d.a data dest)
    (h : Invariant c (.compare dest cap) data s) :
    ∃ t, At c data (if dest = Registered.saved c.d.l then 84 else 74) t ∧
      Registers c t (.setup dest cap) ∧ Route c s (events os c.d.key .compare) t := by
  obtain ⟨ready,pc,regs⟩ := h
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,src⟩ := regs
  let a := (set s 9 (reg s 27 + reg s 26)).advancePC
  have first : Route c s [cpu c.d.key 71 none] a := by
    refine tick (i := 71) (op := .addSubShift .W64 .ADD (.gpr 9) (.gpr 27) (.gpr 26) .LSL 0)
      (by decide) pc ready.live ready.permission.caller (by decide +kernel) ?_ trivial ?_
    · change Event.caller s.pc none = _
      rw [pc];rfl
    · simp [a,set,reg,HeapAlloc.ARM64.reg,program,Program.evalInst,execInstWithSvc,evalAddSub,
        State.readReg,State.writeReg,addCarry,shiftVal,shift64]
  have dst : reg a 9 = Offset c.d.b.state dest := by
    change reg s 27 + reg s 26 = _
    rw [r₁,r₅];rfl
  have ha : At c data 72 a := by
    refine ⟨⟨ready.view,ready.permission,ready.frame,ready.live,ready.sp,ready.vectors,ready.platform⟩,?_⟩
    change s.pc+4 = _
    rw [pc];change Offset c.d.b.entry 284 + 4 = Offset c.d.b.entry 288
    unfold Offset;bv_omega
  obtain ⟨p,hp⟩ := branchEq (yes := 84) (no := 74) 9 25 44 (dest = Registered.saved c.d.l) ha
    (by decide) (by decide) (by decide +kernel) (by decide +kernel)
    (by unfold address;bv_omega) rfl (by rw [dst,show reg a 25 = _ from src];exact pointerEq plan)
  exact ⟨_,hp,⟨r₁,r₂,r₃,r₄,r₅,r₆,src,dst⟩,first.cons p⟩

theorem skipCopy (plan : CopyPlan c.d.a data dest) (same : dest = Registered.saved c.d.l)
    (h : Invariant c (.compare dest cap) data s) :
    Reaches c s .compare (.publishing dest cap) (compact c.d.a data dest) := by
  obtain ⟨t,ht,rt,path⟩ := compareBlock plan h
  rw [if_pos same] at ht
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,_⟩ := rt
  rw [skipCompact plan same]
  exact finishBlock ⟨ht.1,ht.2,r₁,r₂,r₃,r₄,r₅,r₆⟩ path trivial

theorem needCopy (plan : CopyPlan c.d.a data dest) (ne : dest ≠ Registered.saved c.d.l)
    (h : Invariant c (.compare dest cap) data s) :
    Reaches c s .compare (.setup dest cap) data := by
  obtain ⟨t,ht,rt,path⟩ := compareBlock plan h
  rw [if_neg ne] at ht
  exact finishBlock ⟨ht.1,ht.2,rt⟩ path trivial


end Quic.HistoryReserve.ARM64
