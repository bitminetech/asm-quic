import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64ReleaseTail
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
set_option linter.unusedSimpArgs false

theorem run300 {data : Bytes} {x : Address} (h : At c data 300 s)
    (ptr : s.regs.get? .x20 = some x) :
    let t := setReg (setReg (phase c s 302) .x10 x) .PC (Offset c.g.d.b.entry 302)
    Route c s [cpu c.g.d.key 300 []] t ∧ At c data 302 t := by
  let q := phase c s 302
  have get : q.regs.get? .x20 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 20)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x20 _ get]
  refine ⟨tick (c := c) (i := 300) (t := setReg q .x10 x) 99 (by decide) rfl
    (by decide) h.2 h.1.stable 302 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · have z : (rX_bits (.Regidx 0)).run q = .ok (0#64) q := rfl
    change (execute_RTYPE (.Regidx 20) (.Regidx 0) (.Regidx 10) .ADD).run q = _
    simp only [execute_RTYPE,run_bind,run_pure,rd,z]
    erw [BitVec.zero_add]
    rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 302).set .x10 x (by simp [scratch,saved]) (by decide)).atPC 302

theorem run302 {data : Bytes} {x : Address}
    (h : At c data 302 s)
    (src : s.regs.get? .x10 = some x)
    (fit : ScratchSlot .linuxRV 128) :
    let t := setReg (spill c (phase c s 304) 128 x) .PC (Offset c.g.d.b.entry 304)
    Route c s [cpu c.g.d.key 302 [(.write,Offset (frame c.g.d.b).base 128,8)]] t ∧ At c data 304 t := by
  let q := phase c s 304
  have ready := h.1.phaseAt 304
  have access : canWrite c.g.d.b (Offset (frame c.g.d.b).base 128) 8 := spillSafe c fit
  have ptr := h.1.sp
  have get : q.regs.get? .x2 = some (frame c.g.d.b).base := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 2)).run q = .ok (frame c.g.d.b).base q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x2 _ get]
  have get' : q.regs.get? .x10 = some x := (read_put_other _ _ _ _ (by decide)).trans src
  have value : (rX_bits (.Regidx 10)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x10 _ get']
  refine ⟨tick (c := c) (i := 302) (t := spill c (phase c s 304) 128 x) 100 (by decide) rfl
    (by decide) h.2 h.1.stable 304 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,ptr,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,Offset (frame c.g.d.b).base 128,8)] at hit
    rw [List.mem_singleton] at hit
    subst op;exact access
  · have effect := storeWord c ready.stable 128 (.Regidx 2) (.Regidx 10) (frame c.g.d.b).base x rd value access (slotAlign c.g.d (i := 128) (by decide) (by decide))
    rw [show x.setWidth (8*8) = x from BitVec.setWidth_eq _] at effect
    exact effect
  · exact read_put _ _ _
  · exact (ready.spilled fit x).atPC 304

theorem run304 {data : Bytes} {x : Address} (h : At c data 304 s)
    (ptr : s.regs.get? .x2 = some x) :
    let t := setReg (setReg (phase c s 306) .x11 (x+128)) .PC (Offset c.g.d.b.entry 306)
    Route c s [cpu c.g.d.key 304 []] t ∧ At c data 306 t := by
  let q := phase c s 306
  have get : q.regs.get? .x2 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 2)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x2 _ get]
  refine ⟨tick (c := c) (i := 304) (t := setReg q .x11 (x+128)) 101 (by decide) rfl
    (by decide) h.2 h.1.stable 306 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · exact add_immediate 128 (.Regidx 2) (.Regidx 11) x rd rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 306).set .x11 (x+128) (by simp [scratch,saved]) (by decide)).atPC 306

theorem run306 {data : Bytes} {x : Address} (h : At c data 306 s)
    (ptr : s.regs.get? .x25 = some x) :
    let t := setReg (setReg (phase c s 308) .x10 x) .PC (Offset c.g.d.b.entry 308)
    Route c s [cpu c.g.d.key 306 []] t ∧ At c data 308 t := by
  let q := phase c s 308
  have get : q.regs.get? .x25 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 25)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x25 _ get]
  refine ⟨tick (c := c) (i := 306) (t := setReg q .x10 x) 102 (by decide) rfl
    (by decide) h.2 h.1.stable 308 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · have z : (rX_bits (.Regidx 0)).run q = .ok (0#64) q := rfl
    change (execute_RTYPE (.Regidx 25) (.Regidx 0) (.Regidx 10) .ADD).run q = _
    simp only [execute_RTYPE,run_bind,run_pure,rd,z]
    erw [BitVec.zero_add]
    rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 308).set .x10 x (by simp [scratch,saved]) (by decide)).atPC 308

end Quic.HistoryReserve.RVBody
