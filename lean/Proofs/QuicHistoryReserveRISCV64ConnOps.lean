import Proofs.QuicHistoryReserveConn
import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Next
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

theorem run94 {data : Bytes} {x : Address} (h : At c data 94 s)
    (ptr : s.regs.get? .x18 = some x) :
    let t := setReg (setReg (phase c s 98) .x31 (x+2047)) .PC (Offset c.g.d.b.entry 98)
    Route c s [cpu c.g.d.key 94 []] t ∧ At c data 98 t := by
  let q := phase c s 98
  have get : q.regs.get? .x18 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 18)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x18 _ get]
  refine ⟨tick (c := c) (i := 94) (t := setReg q .x31 (x+2047)) 33 (by decide) rfl
    (by decide) h.2 h.1.stable 98 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · exact add_immediate 2047 (.Regidx 18) (.Regidx 31) x rd rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 98).set .x31 (x+2047) (by simp [scratch,saved]) (by decide)).atPC 98

theorem run98 {data : Bytes} {i : Nat} {p : Address}
    (h : At c data 98 s) (ptr : s.regs.get? .x31 = some p)
    (eq : Offset p 161 = Offset c.g.d.b.state i) (fit : Span c.g.d i 8) :
    let t := setReg (setReg (phase c s 102) .x28 (word data i)) .PC (Offset c.g.d.b.entry 102)
    Route c s [cpu c.g.d.key 98 [(.read,Offset p 161,8)]] t ∧ At c data 102 t := by
  let q := phase c s 102
  have ready := h.1.phaseAt 102
  have access : canRead c.g.d.b (Offset p 161) 8 := by
    rw [eq];exact ⟨.inr rfl,fit.even (by decide),.inl (fit.access (by decide))⟩
  have get : q.regs.get? .x31 = some p := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 31)).run q = .ok p q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x31 _ get]
  have ea : p + sign_extend (m := 64) (161 : BitVec 12) = Offset c.g.d.b.state i := by
    exact eq
  refine ⟨tick (c := c) (i := 98) (t := setReg (phase c s 102) .x28 (word data i)) 34 (by decide) rfl
    (by decide) h.2 h.1.stable 102 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,ptr,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset p 161,8)] at hit
    rw [List.mem_singleton] at hit
    subst op;exact access
  · exact loadRam ready 161 (.Regidx 31) (.Regidx 28) p rd ea fit rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x28 (word data i) (by simp [scratch]) (by decide)).atPC 102

theorem run102 {data : Bytes} {x : Address} (h : At c data 102 s)
    (ptr : s.regs.get? .x18 = some x) :
    let t := setReg (setReg (phase c s 106) .x31 (x+2047)) .PC (Offset c.g.d.b.entry 106)
    Route c s [cpu c.g.d.key 102 []] t ∧ At c data 106 t := by
  let q := phase c s 106
  have get : q.regs.get? .x18 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 18)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x18 _ get]
  refine ⟨tick (c := c) (i := 102) (t := setReg q .x31 (x+2047)) 35 (by decide) rfl
    (by decide) h.2 h.1.stable 106 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · exact add_immediate 2047 (.Regidx 18) (.Regidx 31) x rd rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 106).set .x31 (x+2047) (by simp [scratch,saved]) (by decide)).atPC 106

theorem run106 {data : Bytes} {i : Nat} {p : Address}
    (h : At c data 106 s) (ptr : s.regs.get? .x31 = some p)
    (eq : Offset p 169 = Offset c.g.d.b.state i) (fit : Span c.g.d i 8) :
    let t := setReg (setReg (phase c s 110) .x29 (word data i)) .PC (Offset c.g.d.b.entry 110)
    Route c s [cpu c.g.d.key 106 [(.read,Offset p 169,8)]] t ∧ At c data 110 t := by
  let q := phase c s 110
  have ready := h.1.phaseAt 110
  have access : canRead c.g.d.b (Offset p 169) 8 := by
    rw [eq];exact ⟨.inr rfl,fit.even (by decide),.inl (fit.access (by decide))⟩
  have get : q.regs.get? .x31 = some p := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 31)).run q = .ok p q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x31 _ get]
  have ea : p + sign_extend (m := 64) (169 : BitVec 12) = Offset c.g.d.b.state i := by
    exact eq
  refine ⟨tick (c := c) (i := 106) (t := setReg (phase c s 110) .x29 (word data i)) 36 (by decide) rfl
    (by decide) h.2 h.1.stable 110 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,ptr,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset p 169,8)] at hit
    rw [List.mem_singleton] at hit
    subst op;exact access
  · exact loadRam ready 169 (.Regidx 31) (.Regidx 29) p rd ea fit rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x29 (word data i) (by simp [scratch]) (by decide)).atPC 110

theorem run110 {data : Bytes} {x : Address} (h : At c data 110 s)
    (ptr : s.regs.get? .x28 = some x) :
    let t := setReg (setReg (phase c s 112) .x28 (x <<< (7 : Nat))) .PC (Offset c.g.d.b.entry 112)
    Route c s [cpu c.g.d.key 110 []] t ∧ At c data 112 t := by
  let q := phase c s 112
  have get : q.regs.get? .x28 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 28)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x28 _ get]
  refine ⟨tick (c := c) (i := 110) (t := setReg q .x28 (x <<< (7 : Nat))) 37 (by decide) rfl
    (by decide) h.2 h.1.stable 112 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · change (execute_SHIFTIOP 7 (.Regidx 28) (.Regidx 28) .SLLI).run q = _
    simp only [execute_SHIFTIOP,run_bind,run_pure,rd]
    rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 112).set .x28 (x <<< (7 : Nat)) (by simp [scratch,saved]) (by decide)).atPC 112

theorem run112 {data : Bytes} {x y : Address} (h : At c data 112 s)
    (ptr : s.regs.get? .x28 = some x) (rhs : s.regs.get? .x5 = some y) :
    let t := setReg (setReg (phase c s 114) .x28 (x+y)) .PC (Offset c.g.d.b.entry 114)
    Route c s [cpu c.g.d.key 112 []] t ∧ At c data 114 t := by
  let q := phase c s 114
  have get : q.regs.get? .x28 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 28)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x28 _ get]
  refine ⟨tick (c := c) (i := 112) (t := setReg q .x28 (x+y)) 38 (by decide) rfl
    (by decide) h.2 h.1.stable 114 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · have b : q.regs.get? .x5 = some y := (read_put_other _ _ _ _ (by decide)).trans rhs
    have rd' : (rX_bits (.Regidx 5)).run q = .ok y q := by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ b]
    change (execute_RTYPE (.Regidx 5) (.Regidx 28) (.Regidx 28) .ADD).run q = _
    simp only [execute_RTYPE,run_bind,run_pure,rd,rd']
    rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 114).set .x28 (x+y) (by simp [scratch,saved]) (by decide)).atPC 114

theorem run114 {data : Bytes} {x y : Address} (h : At c data 114 s)
    (ptr : s.regs.get? .x25 = some x) (rhs : s.regs.get? .x20 = some y) :
    let t := setReg (setReg (phase c s 118) .x23 (x+y)) .PC (Offset c.g.d.b.entry 118)
    Route c s [cpu c.g.d.key 114 []] t ∧ At c data 118 t := by
  let q := phase c s 118
  have get : q.regs.get? .x25 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 25)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x25 _ get]
  refine ⟨tick (c := c) (i := 114) (t := setReg q .x23 (x+y)) 39 (by decide) rfl
    (by decide) h.2 h.1.stable 118 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · have b : q.regs.get? .x20 = some y := (read_put_other _ _ _ _ (by decide)).trans rhs
    have rd' : (rX_bits (.Regidx 20)).run q = .ok y q := by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x20 _ b]
    change (execute_RTYPE (.Regidx 20) (.Regidx 25) (.Regidx 23) .ADD).run q = _
    simp only [execute_RTYPE,run_bind,run_pure,rd,rd']
    rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 118).set .x23 (x+y) (by simp [scratch,saved]) (by decide)).atPC 118

end Quic.HistoryReserve.RVBody
