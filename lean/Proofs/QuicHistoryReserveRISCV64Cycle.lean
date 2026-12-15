import Proofs.QuicCloseTimerRISCV64Prefix
import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Enter
noncomputable section
namespace Quic.HistoryReserve.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Registered
open Quic.Baseline (Region)
open Quic.SetLossTimer.RFC9002 (Prefix First)

set_option maxHeartbeats 5000000
set_option maxRecDepth 35000

variable {c : Call} {s t u : RAMMachine}

open Quic.HeapFree.RISCV64 (mappedRead mappedBytesView reg)
open Quic.HeapAlloc.Registered (inside)
open Quic.HeapAlloc (Heap Bytes readLE)

open Quic.CloseTimer.RISCV64 (add_immediate)
open Sail.ConcurrencyInterfaceV1.PreSail

theorem run276 {data : Bytes} {x : Address} (h : At c data 276 s)
    (ptr : s.regs.get? .x23 = some x) :
    let t := setReg (setReg (phase c s 278) .x23 (x+24)) .PC (Offset c.g.d.b.entry 278)
    Route c s [cpu c.g.d.key 276 []] t ∧ At c data 278 t := by
  let q := phase c s 278
  have get : q.regs.get? .x23 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 23)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x23 _ get]
  refine ⟨tick (c := c) (i := 276) (t := setReg q .x23 (x+24)) 91 (by decide) rfl
    (by decide) h.2 h.1.stable 278 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · exact add_immediate 24 (.Regidx 23) (.Regidx 23) x rd rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 278).set .x23 (x+24) (by simp [scratch,saved]) (by decide)).atPC 278

theorem run278 {data : Bytes} {x : Address} (h : At c data 278 s)
    (ptr : s.regs.get? .x5 = some x) :
    let t := setReg (setReg (phase c s 280) .x5 (x+24)) .PC (Offset c.g.d.b.entry 280)
    Route c s [cpu c.g.d.key 278 []] t ∧ At c data 280 t := by
  let q := phase c s 280
  have get : q.regs.get? .x5 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 5)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ get]
  refine ⟨tick (c := c) (i := 278) (t := setReg q .x5 (x+24)) 92 (by decide) rfl
    (by decide) h.2 h.1.stable 280 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · exact add_immediate 24 (.Regidx 5) (.Regidx 5) x rd rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 280).set .x5 (x+24) (by simp [scratch,saved]) (by decide)).atPC 280

theorem run280 {data : Bytes} {x : Address} (h : At c data 280 s)
    (ptr : s.regs.get? .x6 = some x) :
    let t := setReg (setReg (phase c s 282) .x6 (x+(-1))) .PC (Offset c.g.d.b.entry 282)
    Route c s [cpu c.g.d.key 280 []] t ∧ At c data 282 t := by
  let q := phase c s 282
  have get : q.regs.get? .x6 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 6)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x6 _ get]
  refine ⟨tick (c := c) (i := 280) (t := setReg q .x6 (x+(-1))) 93 (by decide) rfl
    (by decide) h.2 h.1.stable 282 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · exact add_immediate (-1) (.Regidx 6) (.Regidx 6) x rd rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 282).set .x6 (x+(-1)) (by simp [scratch,saved]) (by decide)).atPC 282

theorem run282 {data : Bytes} (h : At c data 282 s) :
    let t := setReg (phase c (phase c s 284) 248) .PC (Offset c.g.d.b.entry 248)
    Route c s [cpu c.g.d.key 282 []] t ∧ At c data 248 t := by
  let q := phase c s 284
  refine ⟨tick (c := c) (i := 282) (t := phase c q 248) 94 (by decide) rfl
    (by decide) h.2 h.1.stable 284 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),?_⟩
  · intro op hit;cases hit
  · have staged : q.regs.get? .PC = some (Offset c.g.d.b.entry 282) :=
      (read_put_other _ _ _ _ (by decide)).trans h.2
    have delta : Offset c.g.d.b.entry 282 + sign_extend (m := 64) (-34 : BitVec 21) =
        Offset c.g.d.b.entry 248 := by
      change c.g.d.b.entry + 282#64 + (-34#64) = c.g.d.b.entry + 248#64
      bv_omega
    have permit := permit_jump q (Offset c.g.d.b.entry 248) (alignedCode c (by decide))
      (c.loaded.live q (h.1.phaseAt 284).stable).2.1
    have next : q.regs.get? .nextPC = some (Offset c.g.d.b.entry 284) := read_put _ _ _
    change (execute_JAL (-34) (.Regidx 0)).run q = _
    simp only [execute_JAL,get_next_pc,run_bind,run_read q .nextPC _ next,run_read q .PC _ staged,delta,permit]
    rfl
  · exact ((h.1.phaseAt 284).phaseAt 248).atPC 248

theorem advanceCopy {data next : Bytes} {dest cap i : Nat} (it : Iteration c.g.d dest i data next)
    (h : At c next 276 s) (regs : Registers c s (.copying dest cap i)) :
    ∃ t, Invariant c (.copying dest cap (i+1)) next t ∧
      Route c s [cpu c.g.d.key 276 [],cpu c.g.d.key 278 [],cpu c.g.d.key 280 [],cpu c.g.d.key 282 []] t := by
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,src,dst,n⟩ := regs
  obtain ⟨p₁,h₁⟩ := run276 h src
  obtain ⟨p₂,h₂⟩ := run278 h₁ (x := Offset c.g.d.b.state (dest + 24 * i))
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,dst])
  obtain ⟨p₃,h₃⟩ := run280 h₂ (x := BitVec.ofNat 64 (c.g.d.key.g.count - i))
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,n])
  obtain ⟨p₄,h₄⟩ := run282 h₃
  refine ⟨_,⟨h₄.1,h₄.2,?_⟩,p₁.cons (p₂.cons (p₃.cons p₄))⟩
  have adv (x : Nat) : Offset c.g.d.b.state (x + 24 * i) + 24#64 =
      Offset c.g.d.b.state (x + 24 * (i+1)) := by
    simp only [Offset,Nat.mul_add,Nat.mul_one,BitVec.ofNat_add,BitVec.add_assoc]
  have dec : BitVec.ofNat 64 (c.g.d.key.g.count - i) + 18446744073709551615#64 =
      BitVec.ofNat 64 (c.g.d.key.g.count - (i+1)) := by
    rw [← it.dec];bv_omega
  simp (config := {decide := true}) [Registers,phase,setReg,Quic.RISCV64.LinuxRAM.put,
    Std.ExtDHashMap.get?_insert,r₁,r₂,r₃,r₄,r₅,r₆,adv,dec]

theorem copyRecord {data : Bytes} {dest cap i : Nat}
    (plan : CopyPlan c.g.d.a data dest) (hi : i < (retained c.g.d.a).length)
    (h : Invariant c (.copying dest cap i) (progress c.g.d.a data dest (24 * i)) s) :
    Reaches c s (.move dest i) (.copying dest cap (i+1)) (progress c.g.d.a data dest (24 * (i+1))) := by
  have it := iteration (d := c.g.d) plan hi
  obtain ⟨t,ht,rt,front⟩ := enterCopy it h
  obtain ⟨u,hu,back⟩ := advanceCopy it ht rt
  have path : Route c s (events c.g.d.key (.move dest i)) u := .append front back
  exact finishBlock hu path trivial

end Quic.HistoryReserve.RVBody
