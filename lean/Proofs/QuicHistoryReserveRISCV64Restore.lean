import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Recover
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

theorem run318 {data : Bytes} (h : At c data 318 s) :
    let t := setReg (setReg (phase c s 320) .x1 (savedValue c.g.s 0)) .PC (Offset c.g.d.b.entry 320)
    Route c s [cpu c.g.d.key 318 [(.read,(frame c.g.d.b).base,8)]] t ∧ At c data 320 t := by
  let q := phase c s 320
  have ready := h.1.phaseAt 320
  refine ⟨tick (c := c) (i := 318) (t := setReg q .x1 (savedValue c.g.s 0)) 107 (by decide) rfl
    (by decide) h.2 h.1.stable 320 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,h.1.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,(frame c.g.d.b).base,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    have a := stackRead c (j := 0) (by decide)
    rw [saveAddr] at a
    simpa [Offset] using a
  · exact loadSaved ready (j := 0) (by decide) 0 (.Regidx 1) rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x1 (savedValue c.g.s 0) (by simp [scratch,saved]) (by decide)).atPC 320

theorem run320 {data : Bytes} (h : At c data 320 s) :
    let t := setReg (setReg (phase c s 322) .x8 (savedValue c.g.s 1)) .PC (Offset c.g.d.b.entry 322)
    Route c s [cpu c.g.d.key 320 [(.read,Offset (frame c.g.d.b).base 8,8)]] t ∧ At c data 322 t := by
  let q := phase c s 322
  have ready := h.1.phaseAt 322
  refine ⟨tick (c := c) (i := 320) (t := setReg q .x8 (savedValue c.g.s 1)) 108 (by decide) rfl
    (by decide) h.2 h.1.stable 322 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,h.1.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset (frame c.g.d.b).base 8,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackRead c (j := 1) (by decide)
  · exact loadSaved ready (j := 1) (by decide) 8 (.Regidx 8) rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x8 (savedValue c.g.s 1) (by simp [scratch,saved]) (by decide)).atPC 322

theorem run322 {data : Bytes} (h : At c data 322 s) :
    let t := setReg (setReg (phase c s 324) .x9 (savedValue c.g.s 2)) .PC (Offset c.g.d.b.entry 324)
    Route c s [cpu c.g.d.key 322 [(.read,Offset (frame c.g.d.b).base 16,8)]] t ∧ At c data 324 t := by
  let q := phase c s 324
  have ready := h.1.phaseAt 324
  refine ⟨tick (c := c) (i := 322) (t := setReg q .x9 (savedValue c.g.s 2)) 109 (by decide) rfl
    (by decide) h.2 h.1.stable 324 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,h.1.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset (frame c.g.d.b).base 16,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackRead c (j := 2) (by decide)
  · exact loadSaved ready (j := 2) (by decide) 16 (.Regidx 9) rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x9 (savedValue c.g.s 2) (by simp [scratch,saved]) (by decide)).atPC 324

theorem run324 {data : Bytes} (h : At c data 324 s) :
    let t := setReg (setReg (phase c s 326) .x18 (savedValue c.g.s 3)) .PC (Offset c.g.d.b.entry 326)
    Route c s [cpu c.g.d.key 324 [(.read,Offset (frame c.g.d.b).base 24,8)]] t ∧ At c data 326 t := by
  let q := phase c s 326
  have ready := h.1.phaseAt 326
  refine ⟨tick (c := c) (i := 324) (t := setReg q .x18 (savedValue c.g.s 3)) 110 (by decide) rfl
    (by decide) h.2 h.1.stable 326 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,h.1.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset (frame c.g.d.b).base 24,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackRead c (j := 3) (by decide)
  · exact loadSaved ready (j := 3) (by decide) 24 (.Regidx 18) rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x18 (savedValue c.g.s 3) (by simp [scratch,saved]) (by decide)).atPC 326

theorem run326 {data : Bytes} (h : At c data 326 s) :
    let t := setReg (setReg (phase c s 328) .x19 (savedValue c.g.s 4)) .PC (Offset c.g.d.b.entry 328)
    Route c s [cpu c.g.d.key 326 [(.read,Offset (frame c.g.d.b).base 32,8)]] t ∧ At c data 328 t := by
  let q := phase c s 328
  have ready := h.1.phaseAt 328
  refine ⟨tick (c := c) (i := 326) (t := setReg q .x19 (savedValue c.g.s 4)) 111 (by decide) rfl
    (by decide) h.2 h.1.stable 328 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,h.1.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset (frame c.g.d.b).base 32,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackRead c (j := 4) (by decide)
  · exact loadSaved ready (j := 4) (by decide) 32 (.Regidx 19) rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x19 (savedValue c.g.s 4) (by simp [scratch,saved]) (by decide)).atPC 328

theorem run328 {data : Bytes} (h : At c data 328 s) :
    let t := setReg (setReg (phase c s 330) .x20 (savedValue c.g.s 5)) .PC (Offset c.g.d.b.entry 330)
    Route c s [cpu c.g.d.key 328 [(.read,Offset (frame c.g.d.b).base 40,8)]] t ∧ At c data 330 t := by
  let q := phase c s 330
  have ready := h.1.phaseAt 330
  refine ⟨tick (c := c) (i := 328) (t := setReg q .x20 (savedValue c.g.s 5)) 112 (by decide) rfl
    (by decide) h.2 h.1.stable 330 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,h.1.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset (frame c.g.d.b).base 40,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackRead c (j := 5) (by decide)
  · exact loadSaved ready (j := 5) (by decide) 40 (.Regidx 20) rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x20 (savedValue c.g.s 5) (by simp [scratch,saved]) (by decide)).atPC 330

theorem run330 {data : Bytes} (h : At c data 330 s) :
    let t := setReg (setReg (phase c s 332) .x21 (savedValue c.g.s 6)) .PC (Offset c.g.d.b.entry 332)
    Route c s [cpu c.g.d.key 330 [(.read,Offset (frame c.g.d.b).base 48,8)]] t ∧ At c data 332 t := by
  let q := phase c s 332
  have ready := h.1.phaseAt 332
  refine ⟨tick (c := c) (i := 330) (t := setReg q .x21 (savedValue c.g.s 6)) 113 (by decide) rfl
    (by decide) h.2 h.1.stable 332 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,h.1.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset (frame c.g.d.b).base 48,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackRead c (j := 6) (by decide)
  · exact loadSaved ready (j := 6) (by decide) 48 (.Regidx 21) rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x21 (savedValue c.g.s 6) (by simp [scratch,saved]) (by decide)).atPC 332

theorem run332 {data : Bytes} (h : At c data 332 s) :
    let t := setReg (setReg (phase c s 334) .x22 (savedValue c.g.s 7)) .PC (Offset c.g.d.b.entry 334)
    Route c s [cpu c.g.d.key 332 [(.read,Offset (frame c.g.d.b).base 56,8)]] t ∧ At c data 334 t := by
  let q := phase c s 334
  have ready := h.1.phaseAt 334
  refine ⟨tick (c := c) (i := 332) (t := setReg q .x22 (savedValue c.g.s 7)) 114 (by decide) rfl
    (by decide) h.2 h.1.stable 334 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,h.1.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset (frame c.g.d.b).base 56,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackRead c (j := 7) (by decide)
  · exact loadSaved ready (j := 7) (by decide) 56 (.Regidx 22) rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x22 (savedValue c.g.s 7) (by simp [scratch,saved]) (by decide)).atPC 334

theorem run334 {data : Bytes} (h : At c data 334 s) :
    let t := setReg (setReg (phase c s 336) .x23 (savedValue c.g.s 8)) .PC (Offset c.g.d.b.entry 336)
    Route c s [cpu c.g.d.key 334 [(.read,Offset (frame c.g.d.b).base 64,8)]] t ∧ At c data 336 t := by
  let q := phase c s 336
  have ready := h.1.phaseAt 336
  refine ⟨tick (c := c) (i := 334) (t := setReg q .x23 (savedValue c.g.s 8)) 115 (by decide) rfl
    (by decide) h.2 h.1.stable 336 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,h.1.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset (frame c.g.d.b).base 64,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackRead c (j := 8) (by decide)
  · exact loadSaved ready (j := 8) (by decide) 64 (.Regidx 23) rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x23 (savedValue c.g.s 8) (by simp [scratch,saved]) (by decide)).atPC 336

theorem run336 {data : Bytes} (h : At c data 336 s) :
    let t := setReg (setReg (phase c s 338) .x24 (savedValue c.g.s 9)) .PC (Offset c.g.d.b.entry 338)
    Route c s [cpu c.g.d.key 336 [(.read,Offset (frame c.g.d.b).base 72,8)]] t ∧ At c data 338 t := by
  let q := phase c s 338
  have ready := h.1.phaseAt 338
  refine ⟨tick (c := c) (i := 336) (t := setReg q .x24 (savedValue c.g.s 9)) 116 (by decide) rfl
    (by decide) h.2 h.1.stable 338 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,h.1.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset (frame c.g.d.b).base 72,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackRead c (j := 9) (by decide)
  · exact loadSaved ready (j := 9) (by decide) 72 (.Regidx 24) rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x24 (savedValue c.g.s 9) (by simp [scratch,saved]) (by decide)).atPC 338

theorem run338 {data : Bytes} (h : At c data 338 s) :
    let t := setReg (setReg (phase c s 340) .x25 (savedValue c.g.s 10)) .PC (Offset c.g.d.b.entry 340)
    Route c s [cpu c.g.d.key 338 [(.read,Offset (frame c.g.d.b).base 80,8)]] t ∧ At c data 340 t := by
  let q := phase c s 340
  have ready := h.1.phaseAt 340
  refine ⟨tick (c := c) (i := 338) (t := setReg q .x25 (savedValue c.g.s 10)) 117 (by decide) rfl
    (by decide) h.2 h.1.stable 340 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,h.1.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset (frame c.g.d.b).base 80,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackRead c (j := 10) (by decide)
  · exact loadSaved ready (j := 10) (by decide) 80 (.Regidx 25) rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x25 (savedValue c.g.s 10) (by simp [scratch,saved]) (by decide)).atPC 340

theorem run340 {data : Bytes} (h : At c data 340 s) :
    let t := setReg (setReg (phase c s 342) .x26 (savedValue c.g.s 11)) .PC (Offset c.g.d.b.entry 342)
    Route c s [cpu c.g.d.key 340 [(.read,Offset (frame c.g.d.b).base 88,8)]] t ∧ At c data 342 t := by
  let q := phase c s 342
  have ready := h.1.phaseAt 342
  refine ⟨tick (c := c) (i := 340) (t := setReg q .x26 (savedValue c.g.s 11)) 118 (by decide) rfl
    (by decide) h.2 h.1.stable 342 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,h.1.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset (frame c.g.d.b).base 88,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackRead c (j := 11) (by decide)
  · exact loadSaved ready (j := 11) (by decide) 88 (.Regidx 26) rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x26 (savedValue c.g.s 11) (by simp [scratch,saved]) (by decide)).atPC 342

theorem run342 {data : Bytes} (h : At c data 342 s) :
    let t := setReg (setReg (phase c s 344) .x27 (savedValue c.g.s 12)) .PC (Offset c.g.d.b.entry 344)
    Route c s [cpu c.g.d.key 342 [(.read,Offset (frame c.g.d.b).base 96,8)]] t ∧ At c data 344 t := by
  let q := phase c s 344
  have ready := h.1.phaseAt 344
  refine ⟨tick (c := c) (i := 342) (t := setReg q .x27 (savedValue c.g.s 12)) 119 (by decide) rfl
    (by decide) h.2 h.1.stable 344 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,h.1.sp,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset (frame c.g.d.b).base 96,8)] at hit
    rw [List.mem_singleton] at hit
    subst op
    exact stackRead c (j := 12) (by decide)
  · exact loadSaved ready (j := 12) (by decide) 96 (.Regidx 27) rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x27 (savedValue c.g.s 12) (by simp [scratch,saved]) (by decide)).atPC 344

end Quic.HistoryReserve.RVBody
