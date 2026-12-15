import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Save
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

theorem run2 (h : Saving c 0 2 s) :
    let t := setReg (save c s 0 4) .PC (Offset c.g.d.b.entry 4)
    Route c s [cpu c.g.d.key 2 [(.write,(frame c.g.d.b).base,8)]] t ∧ Saving c 1 4 t := by
  let q := phase c s 4
  refine ⟨tick (c := c) (i := 2) (t := save c s 0 4) 1 (by decide) rfl
    (by decide) h.pcAt h.stable 4 (by decide +kernel) _ ?_ ?_ ?_ ?_,saveOne h (by decide) _⟩
  · simp [observe,reg,h.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,(frame c.g.d.b).base,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    have a := stackWrite c (j := 0) (by decide)
    rw [saveAddr] at a
    simpa [Offset] using a
  · have get : q.regs.get? .x1 = some (savedValue c.g.s 0) :=
      (read_put_other _ _ _ _ (by decide)).trans
        ((h.keep .x1 (by decide) (by decide) (by decide)).trans (readOrig c .x1 (by simp [saved])))
    exact writeSaved h (by decide) 4 0 (.Regidx 1) rfl (by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg]
      exact run_read _ _ _ get)
  · exact read_put _ _ _

theorem run4 (h : Saving c 1 4 s) :
    let t := setReg (save c s 1 6) .PC (Offset c.g.d.b.entry 6)
    Route c s [cpu c.g.d.key 4 [(.write,Offset (frame c.g.d.b).base 8,8)]] t ∧ Saving c 2 6 t := by
  let q := phase c s 6
  refine ⟨tick (c := c) (i := 4) (t := save c s 1 6) 2 (by decide) rfl
    (by decide) h.pcAt h.stable 6 (by decide +kernel) _ ?_ ?_ ?_ ?_,saveOne h (by decide) _⟩
  · simp [observe,reg,h.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,Offset (frame c.g.d.b).base 8,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackWrite c (j := 1) (by decide)
  · have get : q.regs.get? .x8 = some (savedValue c.g.s 1) :=
      (read_put_other _ _ _ _ (by decide)).trans
        ((h.keep .x8 (by decide) (by decide) (by decide)).trans (readOrig c .x8 (by simp [saved])))
    exact writeSaved h (by decide) 6 8 (.Regidx 8) rfl (by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg]
      exact run_read _ _ _ get)
  · exact read_put _ _ _

theorem run6 (h : Saving c 2 6 s) :
    let t := setReg (save c s 2 8) .PC (Offset c.g.d.b.entry 8)
    Route c s [cpu c.g.d.key 6 [(.write,Offset (frame c.g.d.b).base 16,8)]] t ∧ Saving c 3 8 t := by
  let q := phase c s 8
  refine ⟨tick (c := c) (i := 6) (t := save c s 2 8) 3 (by decide) rfl
    (by decide) h.pcAt h.stable 8 (by decide +kernel) _ ?_ ?_ ?_ ?_,saveOne h (by decide) _⟩
  · simp [observe,reg,h.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,Offset (frame c.g.d.b).base 16,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackWrite c (j := 2) (by decide)
  · have get : q.regs.get? .x9 = some (savedValue c.g.s 2) :=
      (read_put_other _ _ _ _ (by decide)).trans
        ((h.keep .x9 (by decide) (by decide) (by decide)).trans (readOrig c .x9 (by simp [saved])))
    exact writeSaved h (by decide) 8 16 (.Regidx 9) rfl (by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg]
      exact run_read _ _ _ get)
  · exact read_put _ _ _

theorem run8 (h : Saving c 3 8 s) :
    let t := setReg (save c s 3 10) .PC (Offset c.g.d.b.entry 10)
    Route c s [cpu c.g.d.key 8 [(.write,Offset (frame c.g.d.b).base 24,8)]] t ∧ Saving c 4 10 t := by
  let q := phase c s 10
  refine ⟨tick (c := c) (i := 8) (t := save c s 3 10) 4 (by decide) rfl
    (by decide) h.pcAt h.stable 10 (by decide +kernel) _ ?_ ?_ ?_ ?_,saveOne h (by decide) _⟩
  · simp [observe,reg,h.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,Offset (frame c.g.d.b).base 24,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackWrite c (j := 3) (by decide)
  · have get : q.regs.get? .x18 = some (savedValue c.g.s 3) :=
      (read_put_other _ _ _ _ (by decide)).trans
        ((h.keep .x18 (by decide) (by decide) (by decide)).trans (readOrig c .x18 (by simp [saved])))
    exact writeSaved h (by decide) 10 24 (.Regidx 18) rfl (by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg]
      exact run_read _ _ _ get)
  · exact read_put _ _ _

theorem run10 (h : Saving c 4 10 s) :
    let t := setReg (save c s 4 12) .PC (Offset c.g.d.b.entry 12)
    Route c s [cpu c.g.d.key 10 [(.write,Offset (frame c.g.d.b).base 32,8)]] t ∧ Saving c 5 12 t := by
  let q := phase c s 12
  refine ⟨tick (c := c) (i := 10) (t := save c s 4 12) 5 (by decide) rfl
    (by decide) h.pcAt h.stable 12 (by decide +kernel) _ ?_ ?_ ?_ ?_,saveOne h (by decide) _⟩
  · simp [observe,reg,h.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,Offset (frame c.g.d.b).base 32,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackWrite c (j := 4) (by decide)
  · have get : q.regs.get? .x19 = some (savedValue c.g.s 4) :=
      (read_put_other _ _ _ _ (by decide)).trans
        ((h.keep .x19 (by decide) (by decide) (by decide)).trans (readOrig c .x19 (by simp [saved])))
    exact writeSaved h (by decide) 12 32 (.Regidx 19) rfl (by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg]
      exact run_read _ _ _ get)
  · exact read_put _ _ _

theorem run12 (h : Saving c 5 12 s) :
    let t := setReg (save c s 5 14) .PC (Offset c.g.d.b.entry 14)
    Route c s [cpu c.g.d.key 12 [(.write,Offset (frame c.g.d.b).base 40,8)]] t ∧ Saving c 6 14 t := by
  let q := phase c s 14
  refine ⟨tick (c := c) (i := 12) (t := save c s 5 14) 6 (by decide) rfl
    (by decide) h.pcAt h.stable 14 (by decide +kernel) _ ?_ ?_ ?_ ?_,saveOne h (by decide) _⟩
  · simp [observe,reg,h.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,Offset (frame c.g.d.b).base 40,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackWrite c (j := 5) (by decide)
  · have get : q.regs.get? .x20 = some (savedValue c.g.s 5) :=
      (read_put_other _ _ _ _ (by decide)).trans
        ((h.keep .x20 (by decide) (by decide) (by decide)).trans (readOrig c .x20 (by simp [saved])))
    exact writeSaved h (by decide) 14 40 (.Regidx 20) rfl (by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg]
      exact run_read _ _ _ get)
  · exact read_put _ _ _

theorem run14 (h : Saving c 6 14 s) :
    let t := setReg (save c s 6 16) .PC (Offset c.g.d.b.entry 16)
    Route c s [cpu c.g.d.key 14 [(.write,Offset (frame c.g.d.b).base 48,8)]] t ∧ Saving c 7 16 t := by
  let q := phase c s 16
  refine ⟨tick (c := c) (i := 14) (t := save c s 6 16) 7 (by decide) rfl
    (by decide) h.pcAt h.stable 16 (by decide +kernel) _ ?_ ?_ ?_ ?_,saveOne h (by decide) _⟩
  · simp [observe,reg,h.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,Offset (frame c.g.d.b).base 48,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackWrite c (j := 6) (by decide)
  · have get : q.regs.get? .x21 = some (savedValue c.g.s 6) :=
      (read_put_other _ _ _ _ (by decide)).trans
        ((h.keep .x21 (by decide) (by decide) (by decide)).trans (readOrig c .x21 (by simp [saved])))
    exact writeSaved h (by decide) 16 48 (.Regidx 21) rfl (by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg]
      exact run_read _ _ _ get)
  · exact read_put _ _ _

theorem run16 (h : Saving c 7 16 s) :
    let t := setReg (save c s 7 18) .PC (Offset c.g.d.b.entry 18)
    Route c s [cpu c.g.d.key 16 [(.write,Offset (frame c.g.d.b).base 56,8)]] t ∧ Saving c 8 18 t := by
  let q := phase c s 18
  refine ⟨tick (c := c) (i := 16) (t := save c s 7 18) 8 (by decide) rfl
    (by decide) h.pcAt h.stable 18 (by decide +kernel) _ ?_ ?_ ?_ ?_,saveOne h (by decide) _⟩
  · simp [observe,reg,h.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,Offset (frame c.g.d.b).base 56,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackWrite c (j := 7) (by decide)
  · have get : q.regs.get? .x22 = some (savedValue c.g.s 7) :=
      (read_put_other _ _ _ _ (by decide)).trans
        ((h.keep .x22 (by decide) (by decide) (by decide)).trans (readOrig c .x22 (by simp [saved])))
    exact writeSaved h (by decide) 18 56 (.Regidx 22) rfl (by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg]
      exact run_read _ _ _ get)
  · exact read_put _ _ _

theorem run18 (h : Saving c 8 18 s) :
    let t := setReg (save c s 8 20) .PC (Offset c.g.d.b.entry 20)
    Route c s [cpu c.g.d.key 18 [(.write,Offset (frame c.g.d.b).base 64,8)]] t ∧ Saving c 9 20 t := by
  let q := phase c s 20
  refine ⟨tick (c := c) (i := 18) (t := save c s 8 20) 9 (by decide) rfl
    (by decide) h.pcAt h.stable 20 (by decide +kernel) _ ?_ ?_ ?_ ?_,saveOne h (by decide) _⟩
  · simp [observe,reg,h.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,Offset (frame c.g.d.b).base 64,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackWrite c (j := 8) (by decide)
  · have get : q.regs.get? .x23 = some (savedValue c.g.s 8) :=
      (read_put_other _ _ _ _ (by decide)).trans
        ((h.keep .x23 (by decide) (by decide) (by decide)).trans (readOrig c .x23 (by simp [saved])))
    exact writeSaved h (by decide) 20 64 (.Regidx 23) rfl (by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg]
      exact run_read _ _ _ get)
  · exact read_put _ _ _

theorem run20 (h : Saving c 9 20 s) :
    let t := setReg (save c s 9 22) .PC (Offset c.g.d.b.entry 22)
    Route c s [cpu c.g.d.key 20 [(.write,Offset (frame c.g.d.b).base 72,8)]] t ∧ Saving c 10 22 t := by
  let q := phase c s 22
  refine ⟨tick (c := c) (i := 20) (t := save c s 9 22) 10 (by decide) rfl
    (by decide) h.pcAt h.stable 22 (by decide +kernel) _ ?_ ?_ ?_ ?_,saveOne h (by decide) _⟩
  · simp [observe,reg,h.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,Offset (frame c.g.d.b).base 72,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackWrite c (j := 9) (by decide)
  · have get : q.regs.get? .x24 = some (savedValue c.g.s 9) :=
      (read_put_other _ _ _ _ (by decide)).trans
        ((h.keep .x24 (by decide) (by decide) (by decide)).trans (readOrig c .x24 (by simp [saved])))
    exact writeSaved h (by decide) 22 72 (.Regidx 24) rfl (by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg]
      exact run_read _ _ _ get)
  · exact read_put _ _ _

theorem run22 (h : Saving c 10 22 s) :
    let t := setReg (save c s 10 24) .PC (Offset c.g.d.b.entry 24)
    Route c s [cpu c.g.d.key 22 [(.write,Offset (frame c.g.d.b).base 80,8)]] t ∧ Saving c 11 24 t := by
  let q := phase c s 24
  refine ⟨tick (c := c) (i := 22) (t := save c s 10 24) 11 (by decide) rfl
    (by decide) h.pcAt h.stable 24 (by decide +kernel) _ ?_ ?_ ?_ ?_,saveOne h (by decide) _⟩
  · simp [observe,reg,h.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,Offset (frame c.g.d.b).base 80,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackWrite c (j := 10) (by decide)
  · have get : q.regs.get? .x25 = some (savedValue c.g.s 10) :=
      (read_put_other _ _ _ _ (by decide)).trans
        ((h.keep .x25 (by decide) (by decide) (by decide)).trans (readOrig c .x25 (by simp [saved])))
    exact writeSaved h (by decide) 24 80 (.Regidx 25) rfl (by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg]
      exact run_read _ _ _ get)
  · exact read_put _ _ _

theorem run24 (h : Saving c 11 24 s) :
    let t := setReg (save c s 11 26) .PC (Offset c.g.d.b.entry 26)
    Route c s [cpu c.g.d.key 24 [(.write,Offset (frame c.g.d.b).base 88,8)]] t ∧ Saving c 12 26 t := by
  let q := phase c s 26
  refine ⟨tick (c := c) (i := 24) (t := save c s 11 26) 12 (by decide) rfl
    (by decide) h.pcAt h.stable 26 (by decide +kernel) _ ?_ ?_ ?_ ?_,saveOne h (by decide) _⟩
  · simp [observe,reg,h.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,Offset (frame c.g.d.b).base 88,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackWrite c (j := 11) (by decide)
  · have get : q.regs.get? .x26 = some (savedValue c.g.s 11) :=
      (read_put_other _ _ _ _ (by decide)).trans
        ((h.keep .x26 (by decide) (by decide) (by decide)).trans (readOrig c .x26 (by simp [saved])))
    exact writeSaved h (by decide) 26 88 (.Regidx 26) rfl (by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg]
      exact run_read _ _ _ get)
  · exact read_put _ _ _

theorem run26 (h : Saving c 12 26 s) :
    let t := setReg (save c s 12 28) .PC (Offset c.g.d.b.entry 28)
    Route c s [cpu c.g.d.key 26 [(.write,Offset (frame c.g.d.b).base 96,8)]] t ∧ Saving c 13 28 t := by
  let q := phase c s 28
  refine ⟨tick (c := c) (i := 26) (t := save c s 12 28) 13 (by decide) rfl
    (by decide) h.pcAt h.stable 28 (by decide +kernel) _ ?_ ?_ ?_ ?_,saveOne h (by decide) _⟩
  · simp [observe,reg,h.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,Offset (frame c.g.d.b).base 96,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackWrite c (j := 12) (by decide)
  · have get : q.regs.get? .x27 = some (savedValue c.g.s 12) :=
      (read_put_other _ _ _ _ (by decide)).trans
        ((h.keep .x27 (by decide) (by decide) (by decide)).trans (readOrig c .x27 (by simp [saved])))
    exact writeSaved h (by decide) 28 96 (.Regidx 27) rfl (by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg]
      exact run_read _ _ _ get)
  · exact read_put _ _ _

end Quic.HistoryReserve.RVBody
