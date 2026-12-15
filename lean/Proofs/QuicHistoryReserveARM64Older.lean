import Expected.QuicHistoryReserveARM64
import Proofs.QuicHistoryReserveARM64Access
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveARM64ScanTime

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

theorem older {i low : Nat} (hi : i < c.d.a.history.entries.length)
    (before : c.d.a.history.entries[i].time < low) (small : low < 2^64)
    (h : Invariant c (.history low i) c.d.a.readByte s) :
    Reaches c s (.older i) (.history low (i+1)) c.d.a.readByte := by
  obtain ⟨b,hb,regs,first⟩ := testTime hi small h
  rw [if_neg (Nat.not_le.mpr before)] at hb
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,src,lo⟩ := regs
  obtain ⟨ready,pc⟩ := hb
  let a := (set b 25 (reg b 25 + 24)).advancePC
  let q := (set a 24 (reg a 24 - 1)).advancePC
  let t := q.setPC (address c.d.b.entry 43)
  have p0 : Route c b [cpu c.d.key 47 none] a := by
    refine tick (i := 47) (op := .addSubImm .W64 .ADD (.gpr 25) (.gpr 25) 24 false)
      (by decide) pc ready.live ready.permission.caller (by decide +kernel) ?_ trivial ?_
    · change Event.caller b.pc none = _
      rw [pc];rfl
    · simp [a,set,reg,HeapAlloc.ARM64.reg,program,Program.evalInst,execInstWithSvc,evalAddSub,
        State.readReg,State.writeReg,addCarry]
  have pa : a.pc = address c.d.b.entry 48 := by
    change b.pc + 4 = _
    rw [pc];unfold address;bv_omega
  have p2 : Route c a [cpu c.d.key 48 none] q := by
    refine tick (i := 48) (op := .addSubImm .W64 .SUB (.gpr 24) (.gpr 24) 1 false)
      (by decide) pa ready.live ready.permission.caller (by decide +kernel) ?_ trivial ?_
    · change Event.caller a.pc none = _
      rw [pa];rfl
    · change (set a 24 (AddWithCarry64 (reg a 24) (~~~(1#64)) true).1).advancePC = _
      rw [subtractOne]
  have pq : q.pc = address c.d.b.entry 49 := by
    change a.pc + 4 = _
    rw [pa];unfold address;bv_omega
  have p3 : Route c q [cpu c.d.key 49 none] t := by
    refine tick (i := 49) (op := .b (-24))
      (by decide) pq ready.live ready.permission.caller (by decide +kernel) ?_ trivial ?_
    · change Event.caller q.pc none = _
      rw [pq];rfl
    · change q.setPC (q.pc + (-24)) = _
      rw [pq,show address c.d.b.entry 49 + (-24) = address c.d.b.entry 43 by unfold address;bv_omega]
  have path : Route c s (events os c.d.key (.older i)) t := .append first (p0.cons (p2.cons p3))
  have cnt : reg b 24 - 1 = BitVec.ofNat 64 (c.d.key.g.times.length-(i+1)) :=
    by rw [r₆];exact timeNext c.d hi
  have next : reg b 25 + 24 = Offset c.d.b.state (c.d.key.g.old + 24*(i+1)) := by
    rw [src];exact ptrNext _ _ _
  exact finishBlock (t := t) ⟨⟨ready.view,ready.permission,ready.frame,ready.live,ready.sp,ready.vectors,
    ready.platform⟩,rfl,r₁,r₂,r₃,r₄,r₅,cnt,next,lo⟩ path trivial

end Quic.HistoryReserve.ARM64
