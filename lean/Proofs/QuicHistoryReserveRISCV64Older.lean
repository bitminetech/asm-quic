import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64ScanTime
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

theorem run176 {data : Bytes} {x : Address} (h : At c data 176 s)
    (ptr : s.regs.get? .x23 = some x) :
    let t := setReg (setReg (phase c s 178) .x23 (x+24)) .PC (Offset c.g.d.b.entry 178)
    Route c s [cpu c.g.d.key 176 []] t ∧ At c data 178 t := by
  let q := phase c s 178
  have get : q.regs.get? .x23 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 23)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x23 _ get]
  refine ⟨tick (c := c) (i := 176) (t := setReg q .x23 (x+24)) 58 (by decide) rfl
    (by decide) h.2 h.1.stable 178 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · exact add_immediate 24 (.Regidx 23) (.Regidx 23) x rd rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 178).set .x23 (x+24) (by simp [scratch,saved]) (by decide)).atPC 178

theorem run178 {data : Bytes} {x : Address} (h : At c data 178 s)
    (ptr : s.regs.get? .x22 = some x) :
    let t := setReg (setReg (phase c s 180) .x22 (x+(-1))) .PC (Offset c.g.d.b.entry 180)
    Route c s [cpu c.g.d.key 178 []] t ∧ At c data 180 t := by
  let q := phase c s 180
  have get : q.regs.get? .x22 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 22)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x22 _ get]
  refine ⟨tick (c := c) (i := 178) (t := setReg q .x22 (x+(-1))) 59 (by decide) rfl
    (by decide) h.2 h.1.stable 180 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · exact add_immediate (-1) (.Regidx 22) (.Regidx 22) x rd rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 180).set .x22 (x+(-1)) (by simp [scratch,saved]) (by decide)).atPC 180

theorem run180 {data : Bytes} (h : At c data 180 s) :
    let t := setReg (phase c (phase c s 182) 164) .PC (Offset c.g.d.b.entry 164)
    Route c s [cpu c.g.d.key 180 []] t ∧ At c data 164 t := by
  let q := phase c s 182
  refine ⟨tick (c := c) (i := 180) (t := phase c q 164) 60 (by decide) rfl
    (by decide) h.2 h.1.stable 182 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),?_⟩
  · intro op hit;cases hit
  · have staged : q.regs.get? .PC = some (Offset c.g.d.b.entry 180) :=
      (read_put_other _ _ _ _ (by decide)).trans h.2
    have delta : Offset c.g.d.b.entry 180 + sign_extend (m := 64) (-16 : BitVec 21) =
        Offset c.g.d.b.entry 164 := by
      change c.g.d.b.entry + 180#64 + (-16#64) = c.g.d.b.entry + 164#64
      bv_omega
    have permit := permit_jump q (Offset c.g.d.b.entry 164) (alignedCode c (by decide))
      (c.loaded.live q (h.1.phaseAt 182).stable).2.1
    have next : q.regs.get? .nextPC = some (Offset c.g.d.b.entry 182) := read_put _ _ _
    change (execute_JAL (-16) (.Regidx 0)).run q = _
    simp only [execute_JAL,get_next_pc,run_bind,run_read q .nextPC _ next,run_read q .PC _ staged,delta,permit]
    rfl
  · exact ((h.1.phaseAt 182).phaseAt 164).atPC 164

theorem older {i low : Nat} (hi : i < c.g.d.a.history.entries.length)
    (before : c.g.d.a.history.entries[i].time < low) (small : low < 2^64)
    (h : Invariant c (.history low i) c.g.d.a.readByte s) :
    Reaches c s (.older i) (.history low (i+1)) c.g.d.a.readByte := by
  obtain ⟨b,hb,regs,first⟩ := testTime hi small h
  rw [if_neg (Nat.not_le.mpr before)] at hb
  obtain ⟨r₁,r₂,r₃,r₄,r₅,r₆,src,lo⟩ := regs
  obtain ⟨p₁,h₁⟩ := run176 hb src
  obtain ⟨p₂,h₂⟩ := run178 h₁ (x := BitVec.ofNat 64 (c.g.d.key.g.times.length - i))
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,r₆])
  obtain ⟨p₃,h₃⟩ := run180 h₂
  have path := Route.append first (p₁.cons (p₂.cons p₃))
  refine finishBlock ⟨h₃.1,h₃.2,?_⟩ path trivial
  have adv (x : Nat) : Offset c.g.d.b.state (x + 24 * i) + 24#64 =
      Offset c.g.d.b.state (x + 24 * (i+1)) := ptrNext _ _ _
  have dec : BitVec.ofNat 64 (c.g.d.key.g.times.length - i) + 18446744073709551615#64 =
      BitVec.ofNat 64 (c.g.d.key.g.times.length - (i+1)) := by
    rw [← timeNext c.g.d hi];bv_omega
  simp (config := {decide := true}) [Registers,phase,setReg,Quic.RISCV64.LinuxRAM.put,
    Std.ExtDHashMap.get?_insert,r₁,r₂,r₃,r₄,r₅,lo,adv,dec]
end Quic.HistoryReserve.RVBody
