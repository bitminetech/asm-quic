import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64Found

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

theorem nextSlot {i : Nat} (hi : i < c.d.a.ring.length) (skip : qualified c.d.a.ring[i] = false)
    (h : Invariant c (.ring i) c.d.a.readByte s) :
    Reaches c s (.ringNext i) (.ring (i+1)) c.d.a.readByte := by
  obtain ⟨b,hb,regs,first⟩ := ringGate hi h
  rw [if_neg (by rw [skip];decide)] at hb
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,base,ptr,cnt,src⟩ := regs
  let x := reg b 12 + 128
  let a := (set b 12 x).advancePC
  let q := (a.setPState (cmpFlags x (reg b 21))).advancePC
  let v := Offset c.d.b.state (c.d.key.g.slot (i+1))
  let u := (set q 12 v).advancePC
  let z := (set u 13 (reg b 13 - 1)).advancePC
  have p₁ : Route c b [cpu c.d.key 36 none] a := by
    refine tick (i := 36) (op := .addSubImm .W64 .ADD (.gpr 12) (.gpr 12) 128 false)
      (by decide) hb.2 hb.1.live hb.1.permission.caller (by decide +kernel) ?_ trivial ?_
    · change Event.caller b.pc none = _
      rw [hb.2];rfl
    · simp [a,x,set,reg,HeapAlloc.ARM64.reg,program,Program.evalInst,execInstWithSvc,evalAddSub,
        State.readReg,State.writeReg,addCarry]
  have pa : a.pc = address c.d.b.entry 37 := by
    change b.pc+4 = _;rw [hb.2,nextAddress]
  have p₂ : Route c a [cpu c.d.key 37 none] q := by
    refine tick (i := 37) (op := .addSubShift .W64 .SUBS .xzr (.gpr 12) (.gpr 21) .LSL 0)
      (by decide) pa hb.1.live hb.1.permission.caller (by decide +kernel) ?_ trivial ?_
    · change Event.caller a.pc none = _
      rw [pa];rfl
    · simp [q,a,set,reg,HeapAlloc.ARM64.reg,program,Program.evalInst,execInstWithSvc,evalAddSub,
        shiftVal,shift64,State.readReg,State.writeReg,cmpFlags,State.writeReg64,State.readReg64,
        State.advancePC,RegFile.read,RegFile.write]
  have pq : q.pc = address c.d.b.entry 38 := by
    change a.pc+4 = _;rw [pa,nextAddress]
  have p₃ : Route c q [cpu c.d.key 38 none] u := by
    refine tick (i := 38) (op := .condSelect .W64 .CSEL (.gpr 12) (.gpr 9) (.gpr 12) .EQ)
      (by decide) pq hb.1.live hb.1.permission.caller (by decide +kernel) ?_ trivial ?_
    · change Event.caller q.pc none = _
      rw [pq];rfl
    · change (set q 12 (if ConditionHolds .EQ (cmpFlags x (reg b 21)) then reg b 9 else x)).advancePC = _
      have eq : (if ConditionHolds .EQ (cmpFlags x (reg b 21)) then reg b 9 else x) = v := by
        unfold x
        simp only [cmpFlag,ptr,r₃,base,slotWrap c.d hi]
        exact slotStep c.d hi
      rw [eq]
  have pu : u.pc = address c.d.b.entry 39 := by
    change q.pc+4 = _;rw [pq,nextAddress]
  have p₄ : Route c u [cpu c.d.key 39 none] z := by
    refine tick (i := 39) (op := .addSubImm .W64 .SUB (.gpr 13) (.gpr 13) 1 false)
      (by decide) pu hb.1.live hb.1.permission.caller (by decide +kernel) ?_ trivial ?_
    · change Event.caller u.pc none = _
      rw [pu];rfl
    · change (set u 13 (AddWithCarry64 (reg b 13) (~~~(1#64)) true).1).advancePC = _
      rw [subtractOne]
  have hz : At c c.d.a.readByte 40 z := by
    refine ⟨⟨hb.1.view,hb.1.permission,hb.1.frame,hb.1.live,hb.1.sp,hb.1.vectors,hb.1.platform⟩,?_⟩
    change u.pc+4 = _;rw [pu,nextAddress]
  obtain ⟨last,ht⟩ := jumpAt (yes := 28) (-48) hz (by decide) (by decide +kernel)
    (by unfold address;bv_omega)
  let t := z.setPC (address c.d.b.entry 28)
  have path : Route c s (events os c.d.key (.ringNext i)) t :=
    .append first (p₁.cons (p₂.cons (p₃.cons (p₄.cons last))))
  have dec : reg b 13 - 1 = BitVec.ofNat 64 (c.d.key.g.ring.length - (i+1)) := by
    rw [cnt];exact slotDec c.d hi
  exact finishBlock (t := t) ⟨ht.1,ht.2,r₁,r₂,r₃,r₄,r₅,r₆,base,rfl,dec,src⟩ path trivial

end Quic.HistoryReserve.ARM64
