import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Guard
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

theorem run44 {data : Bytes} {p : Address}
    (h : At c data 44 s) (ptr : s.regs.get? .x11 = some p)
    (eq : p = c.g.d.b.request) :
    let t := setReg (setReg (phase c s 48) .x18 (BitVec.ofNat 64 c.g.d.key.g.connection)) .PC (Offset c.g.d.b.entry 48)
    Route c s [cpu c.g.d.key 44 [(.read,p,8)]] t ∧ At c data 48 t := by
  let q := phase c s 48
  have ready := h.1.phaseAt 48
  have access : canRead c.g.d.b (p) 8 := by
    rw [eq];exact ⟨.inr rfl,c.g.d.valid.aligned.2.1,.inr (.inl (inputConn c.g.d))⟩
  have get : q.regs.get? .x11 = some p := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 11)).run q = .ok p q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x11 _ get]
  have ea : p + sign_extend (m := 64) (0 : BitVec 12) = c.g.d.b.request := by
    change p + 0#64 = _;rw [BitVec.add_zero];exact eq
  refine ⟨tick (c := c) (i := 44) (t := setReg (phase c s 48) .x18 (BitVec.ofNat 64 c.g.d.key.g.connection)) 19 (by decide) rfl
    (by decide) h.2 h.1.stable 48 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,ptr,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,p,8)] at hit
    rw [List.mem_singleton] at hit
    subst op;exact access
  · refine loadWord c ready.stable 0 (.Regidx 11) (.Regidx 18) p rd ?_ ?_ ?_
    · rw [ea,← eq];exact access
    · rw [ea];exact c.g.d.valid.aligned.2.1
    · rw [ea,ready.view.loadConn];rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x18 (BitVec.ofNat 64 c.g.d.key.g.connection) (by simp [scratch,saved]) (by decide)).atPC 48

theorem run48 {data : Bytes} {x y : Address} (h : At c data 48 s)
    (ptr : s.regs.get? .x18 = some x) (rhs : s.regs.get? .x25 = some y) :
    let t := setReg (setReg (phase c s 50) .x18 (x+y)) .PC (Offset c.g.d.b.entry 50)
    Route c s [cpu c.g.d.key 48 []] t ∧ At c data 50 t := by
  let q := phase c s 50
  have get : q.regs.get? .x18 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 18)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x18 _ get]
  refine ⟨tick (c := c) (i := 48) (t := setReg q .x18 (x+y)) 20 (by decide) rfl
    (by decide) h.2 h.1.stable 50 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · have b : q.regs.get? .x25 = some y := (read_put_other _ _ _ _ (by decide)).trans rhs
    have rd' : (rX_bits (.Regidx 25)).run q = .ok y q := by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x25 _ b]
    change (execute_RTYPE (.Regidx 25) (.Regidx 18) (.Regidx 18) .ADD).run q = _
    simp only [execute_RTYPE,run_bind,run_pure,rd,rd']
    rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 50).set .x18 (x+y) (by simp [scratch,saved]) (by decide)).atPC 50

theorem run50 {data : Bytes} {x : Address} (h : At c data 50 s)
    (ptr : s.regs.get? .x18 = some x) :
    let t := setReg (setReg (phase c s 54) .x31 (x+2047)) .PC (Offset c.g.d.b.entry 54)
    Route c s [cpu c.g.d.key 50 []] t ∧ At c data 54 t := by
  let q := phase c s 54
  have get : q.regs.get? .x18 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 18)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x18 _ get]
  refine ⟨tick (c := c) (i := 50) (t := setReg q .x31 (x+2047)) 21 (by decide) rfl
    (by decide) h.2 h.1.stable 54 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · exact add_immediate 2047 (.Regidx 18) (.Regidx 31) x rd rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 54).set .x31 (x+2047) (by simp [scratch,saved]) (by decide)).atPC 54

theorem run54 {data : Bytes} {i : Nat} {p : Address}
    (h : At c data 54 s) (ptr : s.regs.get? .x31 = some p)
    (eq : Offset p 145 = Offset c.g.d.b.state i) (fit : Span c.g.d i 8) :
    let t := setReg (setReg (phase c s 58) .x5 (word data i)) .PC (Offset c.g.d.b.entry 58)
    Route c s [cpu c.g.d.key 54 [(.read,Offset p 145,8)]] t ∧ At c data 58 t := by
  let q := phase c s 58
  have ready := h.1.phaseAt 58
  have access : canRead c.g.d.b (Offset p 145) 8 := by
    rw [eq];exact ⟨.inr rfl,fit.even (by decide),.inl (fit.access (by decide))⟩
  have get : q.regs.get? .x31 = some p := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 31)).run q = .ok p q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x31 _ get]
  have ea : p + sign_extend (m := 64) (145 : BitVec 12) = Offset c.g.d.b.state i := by
    exact eq
  refine ⟨tick (c := c) (i := 54) (t := setReg (phase c s 58) .x5 (word data i)) 22 (by decide) rfl
    (by decide) h.2 h.1.stable 58 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,ptr,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset p 145,8)] at hit
    rw [List.mem_singleton] at hit
    subst op;exact access
  · exact loadRam ready 145 (.Regidx 31) (.Regidx 5) p rd ea fit rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x5 (word data i) (by simp [scratch,saved]) (by decide)).atPC 58

theorem run58 {data : Bytes} {x y : Address} (h : At c data 58 s)
    (ptr : s.regs.get? .x5 = some x) (rhs : s.regs.get? .x25 = some y) :
    let t := setReg (setReg (phase c s 60) .x5 (x+y)) .PC (Offset c.g.d.b.entry 60)
    Route c s [cpu c.g.d.key 58 []] t ∧ At c data 60 t := by
  let q := phase c s 60
  have get : q.regs.get? .x5 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 5)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ get]
  refine ⟨tick (c := c) (i := 58) (t := setReg q .x5 (x+y)) 23 (by decide) rfl
    (by decide) h.2 h.1.stable 60 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · have b : q.regs.get? .x25 = some y := (read_put_other _ _ _ _ (by decide)).trans rhs
    have rd' : (rX_bits (.Regidx 25)).run q = .ok y q := by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x25 _ b]
    change (execute_RTYPE (.Regidx 25) (.Regidx 5) (.Regidx 5) .ADD).run q = _
    simp only [execute_RTYPE,run_bind,run_pure,rd,rd']
    rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 60).set .x5 (x+y) (by simp [scratch,saved]) (by decide)).atPC 60

theorem run60 {data : Bytes} {x : Address} (h : At c data 60 s)
    (ptr : s.regs.get? .x18 = some x) :
    let t := setReg (setReg (phase c s 64) .x31 (x+2047)) .PC (Offset c.g.d.b.entry 64)
    Route c s [cpu c.g.d.key 60 []] t ∧ At c data 64 t := by
  let q := phase c s 64
  have get : q.regs.get? .x18 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 18)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x18 _ get]
  refine ⟨tick (c := c) (i := 60) (t := setReg q .x31 (x+2047)) 24 (by decide) rfl
    (by decide) h.2 h.1.stable 64 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · exact add_immediate 2047 (.Regidx 18) (.Regidx 31) x rd rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 64).set .x31 (x+2047) (by simp [scratch,saved]) (by decide)).atPC 64

theorem run64 {data : Bytes} {i : Nat} {p : Address}
    (h : At c data 64 s) (ptr : s.regs.get? .x31 = some p)
    (eq : Offset p 153 = Offset c.g.d.b.state i) (fit : Span c.g.d i 8) :
    let t := setReg (setReg (phase c s 68) .x6 (word data i)) .PC (Offset c.g.d.b.entry 68)
    Route c s [cpu c.g.d.key 64 [(.read,Offset p 153,8)]] t ∧ At c data 68 t := by
  let q := phase c s 68
  have ready := h.1.phaseAt 68
  have access : canRead c.g.d.b (Offset p 153) 8 := by
    rw [eq];exact ⟨.inr rfl,fit.even (by decide),.inl (fit.access (by decide))⟩
  have get : q.regs.get? .x31 = some p := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 31)).run q = .ok p q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x31 _ get]
  have ea : p + sign_extend (m := 64) (153 : BitVec 12) = Offset c.g.d.b.state i := by
    exact eq
  refine ⟨tick (c := c) (i := 64) (t := setReg (phase c s 68) .x6 (word data i)) 25 (by decide) rfl
    (by decide) h.2 h.1.stable 68 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,ptr,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset p 153,8)] at hit
    rw [List.mem_singleton] at hit
    subst op;exact access
  · exact loadRam ready 153 (.Regidx 31) (.Regidx 6) p rd ea fit rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x6 (word data i) (by simp [scratch,saved]) (by decide)).atPC 68

theorem run68 {data : Bytes} {x : Address} (h : At c data 68 s)
    (ptr : s.regs.get? .x6 = some x) :
    let t := setReg (setReg (phase c s 70) .x6 (x <<< (7 : Nat))) .PC (Offset c.g.d.b.entry 70)
    Route c s [cpu c.g.d.key 68 []] t ∧ At c data 70 t := by
  let q := phase c s 70
  have get : q.regs.get? .x6 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 6)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x6 _ get]
  refine ⟨tick (c := c) (i := 68) (t := setReg q .x6 (x <<< (7 : Nat))) 26 (by decide) rfl
    (by decide) h.2 h.1.stable 70 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · change (execute_SHIFTIOP 7 (.Regidx 6) (.Regidx 6) .SLLI).run q = _
    simp only [execute_SHIFTIOP,run_bind,run_pure,rd]
    rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 70).set .x6 (x <<< (7 : Nat)) (by simp [scratch,saved]) (by decide)).atPC 70

theorem run70 {data : Bytes} {x y : Address} (h : At c data 70 s)
    (ptr : s.regs.get? .x5 = some x) (rhs : s.regs.get? .x6 = some y) :
    let t := setReg (setReg (phase c s 74) .x19 (x+y)) .PC (Offset c.g.d.b.entry 74)
    Route c s [cpu c.g.d.key 70 []] t ∧ At c data 74 t := by
  let q := phase c s 74
  have get : q.regs.get? .x5 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 5)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ get]
  refine ⟨tick (c := c) (i := 70) (t := setReg q .x19 (x+y)) 27 (by decide) rfl
    (by decide) h.2 h.1.stable 74 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · have b : q.regs.get? .x6 = some y := (read_put_other _ _ _ _ (by decide)).trans rhs
    have rd' : (rX_bits (.Regidx 6)).run q = .ok y q := by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x6 _ b]
    change (execute_RTYPE (.Regidx 6) (.Regidx 5) (.Regidx 19) .ADD).run q = _
    simp only [execute_RTYPE,run_bind,run_pure,rd,rd']
    rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 74).set .x19 (x+y) (by simp [scratch,saved]) (by decide)).atPC 74

end Quic.HistoryReserve.RVBody
