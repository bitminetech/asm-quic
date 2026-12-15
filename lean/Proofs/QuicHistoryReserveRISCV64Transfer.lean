import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64At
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

open Sail.ConcurrencyInterfaceV1.PreSail
open HeapAlloc (Write)
set_option linter.unusedSimpArgs false

theorem run252 {data : Bytes} {i : Nat} {p : Address}
    (h : At c data 252 s) (ptr : s.regs.get? .x23 = some p)
    (eq : p = Offset c.g.d.b.state i) (fit : Span c.g.d i 8) :
    let t := setReg (setReg (phase c s 256) .x7 (word data i)) .PC (Offset c.g.d.b.entry 256)
    Route c s [cpu c.g.d.key 252 [(.read,p,8)]] t ∧ At c data 256 t := by
  let q := phase c s 256
  have ready := h.1.phaseAt 256
  have access : canRead c.g.d.b (p) 8 := by
    rw [eq];exact ⟨.inr rfl,fit.even (by decide),.inl (fit.access (by decide))⟩
  have get : q.regs.get? .x23 = some p := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 23)).run q = .ok p q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x23 _ get]
  have ea : p + sign_extend (m := 64) (0 : BitVec 12) = Offset c.g.d.b.state i := by
    change p + 0#64 = _;rw [BitVec.add_zero];exact eq
  refine ⟨tick (c := c) (i := 252) (t := setReg (phase c s 256) .x7 (word data i)) 85 (by decide) rfl
    (by decide) h.2 h.1.stable 256 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,ptr,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,p,8)] at hit
    rw [List.mem_singleton] at hit
    subst op;exact access
  · exact loadRam ready 0 (.Regidx 23) (.Regidx 7) p rd ea fit rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x7 (word data i) (by simp [scratch]) (by decide)).atPC 256

theorem run256 {data : Bytes} {i : Nat} {p : Address}
    (h : At c data 256 s) (ptr : s.regs.get? .x23 = some p)
    (eq : Offset p 8 = Offset c.g.d.b.state i) (fit : Span c.g.d i 8) :
    let t := setReg (setReg (phase c s 260) .x28 (word data i)) .PC (Offset c.g.d.b.entry 260)
    Route c s [cpu c.g.d.key 256 [(.read,Offset p 8,8)]] t ∧ At c data 260 t := by
  let q := phase c s 260
  have ready := h.1.phaseAt 260
  have access : canRead c.g.d.b (Offset p 8) 8 := by
    rw [eq];exact ⟨.inr rfl,fit.even (by decide),.inl (fit.access (by decide))⟩
  have get : q.regs.get? .x23 = some p := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 23)).run q = .ok p q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x23 _ get]
  have ea : p + sign_extend (m := 64) (8 : BitVec 12) = Offset c.g.d.b.state i := by
    exact eq
  refine ⟨tick (c := c) (i := 256) (t := setReg (phase c s 260) .x28 (word data i)) 86 (by decide) rfl
    (by decide) h.2 h.1.stable 260 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,ptr,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset p 8,8)] at hit
    rw [List.mem_singleton] at hit
    subst op;exact access
  · exact loadRam ready 8 (.Regidx 23) (.Regidx 28) p rd ea fit rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x28 (word data i) (by simp [scratch]) (by decide)).atPC 260

theorem run260 {data : Bytes} {i : Nat} {p : Address}
    (h : At c data 260 s) (ptr : s.regs.get? .x23 = some p)
    (eq : Offset p 16 = Offset c.g.d.b.state i) (fit : Span c.g.d i 8) :
    let t := setReg (setReg (phase c s 264) .x29 (word data i)) .PC (Offset c.g.d.b.entry 264)
    Route c s [cpu c.g.d.key 260 [(.read,Offset p 16,8)]] t ∧ At c data 264 t := by
  let q := phase c s 264
  have ready := h.1.phaseAt 264
  have access : canRead c.g.d.b (Offset p 16) 8 := by
    rw [eq];exact ⟨.inr rfl,fit.even (by decide),.inl (fit.access (by decide))⟩
  have get : q.regs.get? .x23 = some p := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 23)).run q = .ok p q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x23 _ get]
  have ea : p + sign_extend (m := 64) (16 : BitVec 12) = Offset c.g.d.b.state i := by
    exact eq
  refine ⟨tick (c := c) (i := 260) (t := setReg (phase c s 264) .x29 (word data i)) 87 (by decide) rfl
    (by decide) h.2 h.1.stable 264 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,ptr,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset p 16,8)] at hit
    rw [List.mem_singleton] at hit
    subst op;exact access
  · exact loadRam ready 16 (.Regidx 23) (.Regidx 29) p rd ea fit rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x29 (word data i) (by simp [scratch]) (by decide)).atPC 264

theorem run264 {data : Bytes} {i : Nat} {p x : Address}
    (h : At c data 264 s) (ptr : s.regs.get? .x5 = some p)
    (src : s.regs.get? .x7 = some x)
    (eq : p = Offset c.g.d.b.state i) (fit : Span c.g.d i 8) :
    let t := setReg (ramPut c (phase c s 268) i x) .PC (Offset c.g.d.b.entry 268)
    Route c s [cpu c.g.d.key 264 [(.write,p,8)]] t ∧ At c ((Write.mk i 8 x.toNat).apply data) 268 t := by
  let q := phase c s 268
  have ready := h.1.phaseAt 268
  have access : canWrite c.g.d.b (p) 8 := by
    rw [eq];exact ⟨.inr rfl,fit.even (by decide),.inl (fit.access (by decide))⟩
  have get : q.regs.get? .x5 = some p := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 5)).run q = .ok p q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ get]
  have get' : q.regs.get? .x7 = some x := (read_put_other _ _ _ _ (by decide)).trans src
  have value : (rX_bits (.Regidx 7)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x7 _ get']
  have ea : p + sign_extend (m := 64) (0 : BitVec 12) = Offset c.g.d.b.state i := by
    change p + 0#64 = _;rw [BitVec.add_zero];exact eq
  refine ⟨tick (c := c) (i := 264) (t := ramPut c (phase c s 268) i x) 88 (by decide) rfl
    (by decide) h.2 h.1.stable 268 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,ptr,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,p,8)] at hit
    rw [List.mem_singleton] at hit
    subst op;exact access
  · exact storeRam ready 0 (.Regidx 5) (.Regidx 7) p x rd value ea fit
  · exact read_put _ _ _
  · exact (ready.store fit x).atPC 268

theorem run268 {data : Bytes} {i : Nat} {p x : Address}
    (h : At c data 268 s) (ptr : s.regs.get? .x5 = some p)
    (src : s.regs.get? .x28 = some x)
    (eq : Offset p 8 = Offset c.g.d.b.state i) (fit : Span c.g.d i 8) :
    let t := setReg (ramPut c (phase c s 272) i x) .PC (Offset c.g.d.b.entry 272)
    Route c s [cpu c.g.d.key 268 [(.write,Offset p 8,8)]] t ∧ At c ((Write.mk i 8 x.toNat).apply data) 272 t := by
  let q := phase c s 272
  have ready := h.1.phaseAt 272
  have access : canWrite c.g.d.b (Offset p 8) 8 := by
    rw [eq];exact ⟨.inr rfl,fit.even (by decide),.inl (fit.access (by decide))⟩
  have get : q.regs.get? .x5 = some p := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 5)).run q = .ok p q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ get]
  have get' : q.regs.get? .x28 = some x := (read_put_other _ _ _ _ (by decide)).trans src
  have value : (rX_bits (.Regidx 28)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x28 _ get']
  have ea : p + sign_extend (m := 64) (8 : BitVec 12) = Offset c.g.d.b.state i := by
    exact eq
  refine ⟨tick (c := c) (i := 268) (t := ramPut c (phase c s 272) i x) 89 (by decide) rfl
    (by decide) h.2 h.1.stable 272 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,ptr,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,Offset p 8,8)] at hit
    rw [List.mem_singleton] at hit
    subst op;exact access
  · exact storeRam ready 8 (.Regidx 5) (.Regidx 28) p x rd value ea fit
  · exact read_put _ _ _
  · exact (ready.store fit x).atPC 272

theorem run272 {data : Bytes} {i : Nat} {p x : Address}
    (h : At c data 272 s) (ptr : s.regs.get? .x5 = some p)
    (src : s.regs.get? .x29 = some x)
    (eq : Offset p 16 = Offset c.g.d.b.state i) (fit : Span c.g.d i 8) :
    let t := setReg (ramPut c (phase c s 276) i x) .PC (Offset c.g.d.b.entry 276)
    Route c s [cpu c.g.d.key 272 [(.write,Offset p 16,8)]] t ∧ At c ((Write.mk i 8 x.toNat).apply data) 276 t := by
  let q := phase c s 276
  have ready := h.1.phaseAt 276
  have access : canWrite c.g.d.b (Offset p 16) 8 := by
    rw [eq];exact ⟨.inr rfl,fit.even (by decide),.inl (fit.access (by decide))⟩
  have get : q.regs.get? .x5 = some p := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 5)).run q = .ok p q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ get]
  have get' : q.regs.get? .x29 = some x := (read_put_other _ _ _ _ (by decide)).trans src
  have value : (rX_bits (.Regidx 29)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x29 _ get']
  have ea : p + sign_extend (m := 64) (16 : BitVec 12) = Offset c.g.d.b.state i := by
    exact eq
  refine ⟨tick (c := c) (i := 272) (t := ramPut c (phase c s 276) i x) 90 (by decide) rfl
    (by decide) h.2 h.1.stable 276 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,ptr,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,Offset p 16,8)] at hit
    rw [List.mem_singleton] at hit
    subst op;exact access
  · exact storeRam ready 16 (.Regidx 5) (.Regidx 29) p x rd value ea fit
  · exact read_put _ _ _
  · exact (ready.store fit x).atPC 276

end Quic.HistoryReserve.RVBody
