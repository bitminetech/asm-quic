import Proofs.QuicHistoryReserveRing
import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64RingEnd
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
open Quic.CloseTimer.RISCV64 (add_immediate)

theorem run122 {data : Bytes} {i : Nat} {p : Address}
    (h : At c data 122 s) (ptr : s.regs.get? .x28 = some p)
    (eq : Offset p 16 = Offset c.g.d.b.state i) (fit : Span c.g.d i 8) :
    let t := setReg (setReg (phase c s 126) .x30 (word data i)) .PC (Offset c.g.d.b.entry 126)
    Route c s [cpu c.g.d.key 122 [(.read,Offset p 16,8)]] t ∧ At c data 126 t := by
  let q := phase c s 126
  have ready := h.1.phaseAt 126
  have access : canRead c.g.d.b (Offset p 16) 8 := by
    rw [eq];exact ⟨.inr rfl,fit.even (by decide),.inl (fit.access (by decide))⟩
  have get : q.regs.get? .x28 = some p := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 28)).run q = .ok p q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x28 _ get]
  have ea : p + sign_extend (m := 64) (16 : BitVec 12) = Offset c.g.d.b.state i := by
    exact eq
  refine ⟨tick (c := c) (i := 122) (t := setReg (phase c s 126) .x30 (word data i)) 41 (by decide) rfl
    (by decide) h.2 h.1.stable 126 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,ptr,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset p 16,8)] at hit
    rw [List.mem_singleton] at hit
    subst op;exact access
  · exact loadRam ready 16 (.Regidx 28) (.Regidx 30) p rd ea fit rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x30 (word data i) (by simp [scratch]) (by decide)).atPC 126

theorem run126 {data : Bytes} {x : Address} (h : At c data 126 s)
    (ptr : s.regs.get? .x30 = some x) :
    let t := setReg (setReg (phase c s 130) .x30 (x >>> (24 : Nat))) .PC (Offset c.g.d.b.entry 130)
    Route c s [cpu c.g.d.key 126 []] t ∧ At c data 130 t := by
  let q := phase c s 130
  have get : q.regs.get? .x30 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 30)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x30 _ get]
  refine ⟨tick (c := c) (i := 126) (t := setReg q .x30 (x >>> (24 : Nat))) 42 (by decide) rfl
    (by decide) h.2 h.1.stable 130 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · change (execute_SHIFTIOP 24 (.Regidx 30) (.Regidx 30) .SRLI).run q = _
    simp only [execute_SHIFTIOP,run_bind,run_pure,rd]
    rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 130).set .x30 (x >>> (24 : Nat)) (by simp [scratch,saved]) (by decide)).atPC 130

theorem run130 {data : Bytes} {x : Address} (h : At c data 130 s)
    (ptr : s.regs.get? .x30 = some x) :
    let t := setReg (setReg (phase c s 134) .x30 (x &&& 3)) .PC (Offset c.g.d.b.entry 134)
    Route c s [cpu c.g.d.key 130 []] t ∧ At c data 134 t := by
  let q := phase c s 134
  have get : q.regs.get? .x30 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 30)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x30 _ get]
  refine ⟨tick (c := c) (i := 130) (t := setReg q .x30 (x &&& 3)) 43 (by decide) rfl
    (by decide) h.2 h.1.stable 134 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · change (execute_ITYPE 3 (.Regidx 30) (.Regidx 30) .ANDI).run q = _
    simp only [execute_ITYPE,run_bind,run_pure,rd]
    rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 134).set .x30 (x &&& 3) (by simp [scratch,saved]) (by decide)).atPC 134

theorem run134 {data : Bytes} (h : At c data 134 s) :
    let t := setReg (setReg (phase c s 136) .x31 (3#64)) .PC (Offset c.g.d.b.entry 136)
    Route c s [cpu c.g.d.key 134 []] t ∧ At c data 136 t := by
  let q := phase c s 136
  refine ⟨tick (c := c) (i := 134) (t := setReg q .x31 (3#64)) 44 (by decide) rfl
    (by decide) h.2 h.1.stable 136 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · exact add_immediate 3 (.Regidx 0) (.Regidx 31) 0 rfl rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 136).set .x31 (3#64) (by simp [scratch,saved]) (by decide)).atPC 136

theorem run136 {data : Bytes} {x y : Address} (P : Prop) [Decidable P] (h : At c data 136 s)
    (left : s.regs.get? .x30 = some x) (right : s.regs.get? .x31 = some y) (eq : x = y ↔ P) :
    let pc := if P then 140 else 146
    let q := phase c s 140
    let t := setReg (if P then q else phase c q 146) .PC (Offset c.g.d.b.entry pc)
    Route c s [cpu c.g.d.key 136 []] t ∧ At c data pc t := by
  let q := phase c s 140
  have f := h.1.phaseAt 140
  have a : q.regs.get? .x30 = some x := (read_put_other _ _ _ _ (by decide)).trans left
  have b : q.regs.get? .x31 = some y := (read_put_other _ _ _ _ (by decide)).trans right
  have rd : (rX_bits (.Regidx 30)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x30 _ a]
  have rd' : (rX_bits (.Regidx 31)).run q = .ok y q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x31 _ b]
  by_cases ok : ¬ P
  · simp only [if_neg ok]
    refine ⟨tick (c := c) (i := 136) (t := phase c q 146) 45 (by decide) rfl
      (by decide) h.2 h.1.stable 140 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),
      (f.phaseAt 146).atPC 146⟩
    · intro op hit;cases hit
    · have staged : q.regs.get? .PC = some (Offset c.g.d.b.entry 136) :=
        (read_put_other _ _ _ _ (by decide)).trans h.2
      have delta : Offset c.g.d.b.entry 136 + sign_extend (m := 64) (10 : BitVec 13) =
          Offset c.g.d.b.entry 146 := by
        change c.g.d.b.entry + 136#64 + (10#64) = c.g.d.b.entry + 146#64
        bv_omega
      have permit := permit_jump q (Offset c.g.d.b.entry 146) (alignedCode c (by decide))
        (c.loaded.live q f.stable).2.1
      change (execute_BTYPE (10) (.Regidx 31) (.Regidx 30) .BNE).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',bne,Bool.eq_false_iff.mpr (mt (beq_iff_eq.trans eq).mp ok),Bool.not_false,if_true,
        run_read q .PC _ staged,delta,permit]
      all_goals rfl
  · simp only [if_pos (Classical.byContradiction ok)]
    refine ⟨tick (c := c) (i := 136) (t := q) 45 (by decide) rfl
      (by decide) h.2 h.1.stable 140 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),f.atPC 140⟩
    · intro op hit;cases hit
    · change (execute_BTYPE (10) (.Regidx 31) (.Regidx 30) .BNE).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',bne,(beq_iff_eq.trans eq).mpr (Classical.byContradiction ok),Bool.not_true,Bool.false_eq_true,if_false]
      all_goals rfl

end Quic.HistoryReserve.RVBody
