import Proofs.QuicStreamLostRISCV64Stack
noncomputable section
namespace Quic.StreamLoss.RVBody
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

open Sail.ConcurrencyInterfaceV1.PreSail

theorem run90 {data : Bytes} {x : Address}
    (h : At c data 90 s)
    (src : s.regs.get? .x19 = some x) :
    let t := setReg (spill c (phase c s 92) 112 x) .PC (Offset c.g.d.b.entry 92)
    Tracked c s [cpu c.g.d.key 90 [(.write,Offset (frame c.g.d.b).base 112,8)]] t ∧ At c data 92 t := by
  let q := phase c s 92
  have ready := h.1.phaseAt 92
  have access : canWrite c.g.d.b (Offset (frame c.g.d.b).base 112) 8 := spillSafe c packet0
  have ptr := h.1.sp
  have get : q.regs.get? .x2 = some (frame c.g.d.b).base := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 2)).run q = .ok (frame c.g.d.b).base q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x2 _ get]
  have get' : q.regs.get? .x19 = some x := (read_put_other _ _ _ _ (by decide)).trans src
  have value : (rX_bits (.Regidx 19)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x19 _ get']
  refine ⟨tick (c := c) (i := 90) (t := spill c (phase c s 92) 112 x)
    (store_present c s 92 rfl) 32 (by decide) rfl
    (by decide) h.2 h.1.stable 92 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,ptr,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,Offset (frame c.g.d.b).base 112,8)] at hit
    rw [List.mem_singleton] at hit
    subst op;exact access
  · have effect := storeWord c ready.stable 112 (.Regidx 2) (.Regidx 19) (frame c.g.d.b).base x rd value access (slotAlign c.g.d (i := 112) (by decide) (by decide))
    rw [show x.setWidth (8*8) = x from BitVec.setWidth_eq _] at effect
    exact effect
  · exact read_put _ _ _
  · exact (ready.spilled packet0 x).atPC 92

theorem run92 {data : Bytes} {x : Address}
    (h : At c data 92 s)
    (src : s.regs.get? .x20 = some x) :
    let t := setReg (spill c (phase c s 94) 120 x) .PC (Offset c.g.d.b.entry 94)
    Tracked c s [cpu c.g.d.key 92 [(.write,Offset (frame c.g.d.b).base 120,8)]] t ∧ At c data 94 t := by
  let q := phase c s 94
  have ready := h.1.phaseAt 94
  have access : canWrite c.g.d.b (Offset (frame c.g.d.b).base 120) 8 := spillSafe c packet8
  have ptr := h.1.sp
  have get : q.regs.get? .x2 = some (frame c.g.d.b).base := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 2)).run q = .ok (frame c.g.d.b).base q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x2 _ get]
  have get' : q.regs.get? .x20 = some x := (read_put_other _ _ _ _ (by decide)).trans src
  have value : (rX_bits (.Regidx 20)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x20 _ get']
  refine ⟨tick (c := c) (i := 92) (t := spill c (phase c s 94) 120 x)
    (store_present c s 94 rfl) 33 (by decide) rfl
    (by decide) h.2 h.1.stable 94 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,ptr,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,Offset (frame c.g.d.b).base 120,8)] at hit
    rw [List.mem_singleton] at hit
    subst op;exact access
  · have effect := storeWord c ready.stable 120 (.Regidx 2) (.Regidx 20) (frame c.g.d.b).base x rd value access (slotAlign c.g.d (i := 120) (by decide) (by decide))
    rw [show x.setWidth (8*8) = x from BitVec.setWidth_eq _] at effect
    exact effect
  · exact read_put _ _ _
  · exact (ready.spilled packet8 x).atPC 94

theorem run96 {data : Bytes} {x : Address}
    (h : At c data 96 s)
    (src : s.regs.get? .x5 = some x) :
    let t := setReg (spill c (phase c s 98) 128 x) .PC (Offset c.g.d.b.entry 98)
    Tracked c s [cpu c.g.d.key 96 [(.write,Offset (frame c.g.d.b).base 128,8)]] t ∧ At c data 98 t := by
  let q := phase c s 98
  have ready := h.1.phaseAt 98
  have access : canWrite c.g.d.b (Offset (frame c.g.d.b).base 128) 8 := spillSafe c packet16
  have ptr := h.1.sp
  have get : q.regs.get? .x2 = some (frame c.g.d.b).base := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 2)).run q = .ok (frame c.g.d.b).base q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x2 _ get]
  have get' : q.regs.get? .x5 = some x := (read_put_other _ _ _ _ (by decide)).trans src
  have value : (rX_bits (.Regidx 5)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ get']
  refine ⟨tick (c := c) (i := 96) (t := spill c (phase c s 98) 128 x)
    (store_present c s 98 rfl) 35 (by decide) rfl
    (by decide) h.2 h.1.stable 98 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,ptr,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,Offset (frame c.g.d.b).base 128,8)] at hit
    rw [List.mem_singleton] at hit
    subst op;exact access
  · have effect := storeWord c ready.stable 128 (.Regidx 2) (.Regidx 5) (frame c.g.d.b).base x rd value access (slotAlign c.g.d (i := 128) (by decide) (by decide))
    rw [show x.setWidth (8*8) = x from BitVec.setWidth_eq _] at effect
    exact effect
  · exact read_put _ _ _
  · exact (ready.spilled packet16 x).atPC 98

end Quic.StreamLoss.RVBody
