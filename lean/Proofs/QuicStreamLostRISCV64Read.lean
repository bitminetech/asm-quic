import Proofs.QuicStreamLostFields
import Proofs.QuicStreamLostRISCV64Body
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

open Quic.CloseTimer.RISCV64 (add_immediate)
open Sail.ConcurrencyInterfaceV1.PreSail

theorem run28 {data : Bytes} {x : Address} (h : At c data 28 s)
    (ptr : s.regs.get? .x10 = some x) :
    let t := setReg (setReg (phase c s 30) .x18 x) .PC (Offset c.g.d.b.entry 30)
    Tracked c s [cpu c.g.d.key 28 []] t ∧ At c data 30 t := by
  let q := phase c s 30
  have get : q.regs.get? .x10 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 10)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x10 _ get]
  refine ⟨tick (c := c) (i := 28) (t := setReg q .x18 x)
    ((phase_present c s 30).trans (Quic.HeapFree.RISCV64.present_put _ _ _)) 14 (by decide) rfl
    (by decide) h.2 h.1.stable 30 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · have z : (rX_bits (.Regidx 0)).run q = .ok (0#64) q := rfl
    change (execute_RTYPE (.Regidx 10) (.Regidx 0) (.Regidx 18) .ADD).run q = _
    simp only [execute_RTYPE,run_bind,run_pure,rd,z]
    erw [BitVec.zero_add]
    rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 30).set .x18 x (by simp [scratch,saved]) (by decide)).atPC 30

theorem WordAt.read {a x : Address}
    (h : WordAt c.g.d (mappedBytesView c.g.physical s) a x) :
    mappedBytes (mapping c.g s) a 8 = x := by
  have v : BitVec.ofNat 64 (readLE (mappedBytesView c.g.physical s) a.toNat 8) = x := h.value
  rw [readView c s _ _ h.bound,BitVec.ofNat_toNat] at v
  exact v

theorem run30 (h : At c c.g.d.m 30 s) (ptr : s.regs.get? .x11 = some c.g.d.b.request) :
    let t := setReg (setReg (phase c s 34) .x19 c.g.d.q.first) .PC (Offset c.g.d.b.entry 34)
    Tracked c s [cpu c.g.d.key 30 [(.read,c.g.d.b.request,8)]] t ∧ At c c.g.d.m 34 t := by
  let q := phase c s 34
  have ready := h.1.phaseAt 34
  have v := ready.view.first
  have access : canRead c.g.d.b (c.g.d.b.request) 8 := ⟨.inr rfl,v.aligned,v.grant.imp_right Or.inl⟩
  have get : q.regs.get? .x11 = some c.g.d.b.request := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 11)).run q = .ok c.g.d.b.request q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x11 _ get]
  have ea : c.g.d.b.request + sign_extend (m := 64) (0 : BitVec 12) = c.g.d.b.request := by change _ + 0#64 = _;rw [BitVec.add_zero]
  refine ⟨tick (c := c) (i := 30) (t := setReg q .x19 c.g.d.q.first)
    ((phase_present c s 34).trans (Quic.HeapFree.RISCV64.present_put _ _ _)) 15 (by decide) rfl
    (by decide) h.2 h.1.stable 34 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,ptr,Offset] <;> exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,c.g.d.b.request,8)] at hit
    rw [List.mem_singleton] at hit
    subst op;exact access
  · refine loadWord c ready.stable 0 (.Regidx 11) (.Regidx 19) _ rd ?_ ?_ ?_
    · rw [ea];exact access
    · rw [ea];exact v.aligned
    · rw [ea,WordAt.read v];rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x19 c.g.d.q.first (by simp [scratch,saved]) (by decide)).atPC 34

theorem run34 (h : At c c.g.d.m 34 s) (ptr : s.regs.get? .x11 = some c.g.d.b.request) :
    let t := setReg (setReg (phase c s 38) .x20 c.g.d.q.stop) .PC (Offset c.g.d.b.entry 38)
    Tracked c s [cpu c.g.d.key 34 [(.read,Offset c.g.d.b.request 8,8)]] t ∧ At c c.g.d.m 38 t := by
  let q := phase c s 38
  have ready := h.1.phaseAt 38
  have v := ready.view.stop
  have access : canRead c.g.d.b (Offset c.g.d.b.request 8) 8 := ⟨.inr rfl,v.aligned,v.grant.imp_right Or.inl⟩
  have get : q.regs.get? .x11 = some c.g.d.b.request := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 11)).run q = .ok c.g.d.b.request q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x11 _ get]
  have ea : c.g.d.b.request + sign_extend (m := 64) (8 : BitVec 12) = Offset c.g.d.b.request 8 := rfl
  refine ⟨tick (c := c) (i := 34) (t := setReg q .x20 c.g.d.q.stop)
    ((phase_present c s 38).trans (Quic.HeapFree.RISCV64.present_put _ _ _)) 16 (by decide) rfl
    (by decide) h.2 h.1.stable 38 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,ptr,Offset] <;> exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset c.g.d.b.request 8,8)] at hit
    rw [List.mem_singleton] at hit
    subst op;exact access
  · refine loadWord c ready.stable 8 (.Regidx 11) (.Regidx 20) _ rd ?_ ?_ ?_
    · rw [ea];exact access
    · rw [ea];exact v.aligned
    · rw [ea,WordAt.read v];rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x20 c.g.d.q.stop (by simp [scratch,saved]) (by decide)).atPC 38

theorem run38 (h : At c c.g.d.m 38 s) (ptr : s.regs.get? .x11 = some c.g.d.b.request) :
    let t := setReg (setReg (phase c s 40) .x13 c.g.d.q.fin) .PC (Offset c.g.d.b.entry 40)
    Tracked c s [cpu c.g.d.key 38 [(.read,Offset c.g.d.b.request 16,8)]] t ∧ At c c.g.d.m 40 t := by
  let q := phase c s 40
  have ready := h.1.phaseAt 40
  have v := ready.view.fin
  have access : canRead c.g.d.b (Offset c.g.d.b.request 16) 8 := ⟨.inr rfl,v.aligned,v.grant.imp_right Or.inl⟩
  have get : q.regs.get? .x11 = some c.g.d.b.request := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 11)).run q = .ok c.g.d.b.request q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x11 _ get]
  have ea : c.g.d.b.request + sign_extend (m := 64) (16 : BitVec 12) = Offset c.g.d.b.request 16 := rfl
  refine ⟨tick (c := c) (i := 38) (t := setReg q .x13 c.g.d.q.fin)
    ((phase_present c s 40).trans (Quic.HeapFree.RISCV64.present_put _ _ _)) 17 (by decide) rfl
    (by decide) h.2 h.1.stable 40 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,ptr,Offset] <;> exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset c.g.d.b.request 16,8)] at hit
    rw [List.mem_singleton] at hit
    subst op;exact access
  · refine loadWord c ready.stable 16 (.Regidx 11) (.Regidx 13) _ rd ?_ ?_ ?_
    · rw [ea];exact access
    · rw [ea];exact v.aligned
    · rw [ea,WordAt.read v];rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x13 c.g.d.q.fin (by simp [scratch,saved]) (by decide)).atPC 40

theorem run42 (h : At c c.g.d.m 42 s) (ptr : s.regs.get? .x18 = some c.g.d.b.state) :
    let t := setReg (setReg (phase c s 46) .x5 c.g.d.s.flags) .PC (Offset c.g.d.b.entry 46)
    Tracked c s [cpu c.g.d.key 42 [(.read,Offset c.g.d.b.state 48,8)]] t ∧ At c c.g.d.m 46 t := by
  let q := phase c s 46
  have ready := h.1.phaseAt 46
  have v := ready.view.flagsAt
  have access : canRead c.g.d.b (Offset c.g.d.b.state 48) 8 := ⟨.inr rfl,v.aligned,v.grant.imp_right Or.inl⟩
  have get : q.regs.get? .x18 = some c.g.d.b.state := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 18)).run q = .ok c.g.d.b.state q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x18 _ get]
  have ea : c.g.d.b.state + sign_extend (m := 64) (48 : BitVec 12) = Offset c.g.d.b.state 48 := rfl
  refine ⟨tick (c := c) (i := 42) (t := setReg q .x5 c.g.d.s.flags)
    ((phase_present c s 46).trans (Quic.HeapFree.RISCV64.present_put _ _ _)) 19 (by decide) rfl
    (by decide) h.2 h.1.stable 46 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,ptr,Offset] <;> exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset c.g.d.b.state 48,8)] at hit
    rw [List.mem_singleton] at hit
    subst op;exact access
  · refine loadWord c ready.stable 48 (.Regidx 18) (.Regidx 5) _ rd ?_ ?_ ?_
    · rw [ea];exact access
    · rw [ea];exact v.aligned
    · rw [ea,WordAt.read v];rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x5 c.g.d.s.flags (by simp [scratch,saved]) (by decide)).atPC 46

theorem run56 (h : At c c.g.d.m 56 s) (ptr : s.regs.get? .x18 = some c.g.d.b.state) :
    let t := setReg (setReg (phase c s 60) .x6 c.g.d.s.acks) .PC (Offset c.g.d.b.entry 60)
    Tracked c s [cpu c.g.d.key 56 [(.read,Offset c.g.d.b.state 200,8)]] t ∧ At c c.g.d.m 60 t := by
  let q := phase c s 60
  have ready := h.1.phaseAt 60
  have v := ready.view.acks
  have access : canRead c.g.d.b (Offset c.g.d.b.state 200) 8 := ⟨.inr rfl,v.aligned,v.grant.imp_right Or.inl⟩
  have get : q.regs.get? .x18 = some c.g.d.b.state := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 18)).run q = .ok c.g.d.b.state q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x18 _ get]
  have ea : c.g.d.b.state + sign_extend (m := 64) (200 : BitVec 12) = Offset c.g.d.b.state 200 := rfl
  refine ⟨tick (c := c) (i := 56) (t := setReg q .x6 c.g.d.s.acks)
    ((phase_present c s 60).trans (Quic.HeapFree.RISCV64.present_put _ _ _)) 23 (by decide) rfl
    (by decide) h.2 h.1.stable 60 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,ptr,Offset] <;> exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset c.g.d.b.state 200,8)] at hit
    rw [List.mem_singleton] at hit
    subst op;exact access
  · refine loadWord c ready.stable 200 (.Regidx 18) (.Regidx 6) _ rd ?_ ?_ ?_
    · rw [ea];exact access
    · rw [ea];exact v.aligned
    · rw [ea,WordAt.read v];rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x6 c.g.d.s.acks (by simp [scratch,saved]) (by decide)).atPC 60

theorem run72 (h : At c c.g.d.marked 72 s) (ptr : s.regs.get? .x18 = some c.g.d.b.state) :
    let t := setReg (setReg (phase c s 76) .x5 c.g.d.s.acknowledged) .PC (Offset c.g.d.b.entry 76)
    Tracked c s [cpu c.g.d.key 72 [(.read,Offset c.g.d.b.state 112,8)]] t ∧ At c c.g.d.marked 76 t := by
  let q := phase c s 76
  have ready := h.1.phaseAt 76
  have v := ready.view.frontier
  have access : canRead c.g.d.b (Offset c.g.d.b.state 112) 8 := ⟨.inr rfl,v.aligned,v.grant.imp_right Or.inl⟩
  have get : q.regs.get? .x18 = some c.g.d.b.state := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 18)).run q = .ok c.g.d.b.state q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x18 _ get]
  have ea : c.g.d.b.state + sign_extend (m := 64) (112 : BitVec 12) = Offset c.g.d.b.state 112 := rfl
  refine ⟨tick (c := c) (i := 72) (t := setReg q .x5 c.g.d.s.acknowledged)
    ((phase_present c s 76).trans (Quic.HeapFree.RISCV64.present_put _ _ _)) 27 (by decide) rfl
    (by decide) h.2 h.1.stable 76 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,ptr,Offset] <;> exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset c.g.d.b.state 112,8)] at hit
    rw [List.mem_singleton] at hit
    subst op;exact access
  · refine loadWord c ready.stable 112 (.Regidx 18) (.Regidx 5) _ rd ?_ ?_ ?_
    · rw [ea];exact access
    · rw [ea];exact v.aligned
    · rw [ea,WordAt.read v];rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x5 c.g.d.s.acknowledged (by simp [scratch,saved]) (by decide)).atPC 76

end Quic.StreamLoss.RVBody
