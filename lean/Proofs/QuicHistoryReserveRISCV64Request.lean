import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Prologue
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

theorem run28 {data : Bytes} {x : Address} (h : At c data 28 s)
    (ptr : s.regs.get? .x10 = some x) :
    let t := setReg (setReg (phase c s 30) .x25 x) .PC (Offset c.g.d.b.entry 30)
    Route c s [cpu c.g.d.key 28 []] t ∧ At c data 30 t := by
  let q := phase c s 30
  have get : q.regs.get? .x10 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 10)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x10 _ get]
  refine ⟨tick (c := c) (i := 28) (t := setReg q .x25 x) 14 (by decide) rfl
    (by decide) h.2 h.1.stable 30 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · have z : (rX_bits (.Regidx 0)).run q = .ok (0#64) q := rfl
    change (execute_RTYPE (.Regidx 10) (.Regidx 0) (.Regidx 25) .ADD).run q = _
    simp only [execute_RTYPE,run_bind,run_pure,rd,z]
    erw [BitVec.zero_add]
    rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 30).set .x25 x (by simp [scratch,saved]) (by decide)).atPC 30


theorem run30 {data : Bytes} (h : At c data 30 s) (ptr : s.regs.get? .x11 = some c.g.d.b.request) :
    let t := setReg (setReg (phase c s 32) .x9 (BitVec.ofNat 64 c.g.d.key.g.slots)) .PC (Offset c.g.d.b.entry 32)
    Route c s [cpu c.g.d.key 30 [(.read,Offset c.g.d.b.request 8,8)]] t ∧ At c data 32 t := by
  let q := phase c s 32
  have ready := h.1.phaseAt 32
  have access : canRead c.g.d.b (Offset c.g.d.b.request 8) 8 :=
    ⟨.inr rfl,inputEven c.g.d,.inr (.inl (inputCount c.g.d))⟩
  have get : q.regs.get? .x11 = some c.g.d.b.request := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 11)).run q = .ok c.g.d.b.request q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x11 _ get]
  have ea : c.g.d.b.request + sign_extend (m := 64) (8 : BitVec 12) = Offset c.g.d.b.request 8 := rfl
  refine ⟨tick (c := c) (i := 30) (t := setReg (phase c s 32) .x9 (BitVec.ofNat 64 c.g.d.key.g.slots)) 15 (by decide) rfl
    (by decide) h.2 h.1.stable 32 (by decide +kernel) _ ?_ ?_ ?_ ?_,?_⟩
  · simp [observe,reg,ptr,Offset];exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.read,Offset c.g.d.b.request 8,8)] at hit
    rw [List.mem_singleton] at hit
    subst op;exact access
  · refine loadWord c ready.stable 8 (.Regidx 11) (.Regidx 9) _ rd ?_ ?_ ?_
    · rw [ea];exact access
    · rw [ea];exact inputEven c.g.d
    · rw [ea,ready.view.loadSlots];rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact (ready.set .x9 (BitVec.ofNat 64 c.g.d.key.g.slots) (by simp [scratch,saved]) (by decide)).atPC 32

theorem run32 {data : Bytes} {x : Address} (P : Prop) [Decidable P] (h : At c data 32 s)
    (left : s.regs.get? .x9 = some x) (eq : x = 0 ↔ P) :
    let pc := if P then 312 else 36
    let q := phase c s 36
    let t := setReg (if P then phase c q 312 else q) .PC (Offset c.g.d.b.entry pc)
    Route c s [cpu c.g.d.key 32 []] t ∧ At c data pc t := by
  let q := phase c s 36
  have f := h.1.phaseAt 36
  have a : q.regs.get? .x9 = some x := (read_put_other _ _ _ _ (by decide)).trans left
  have rd : (rX_bits (.Regidx 9)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x9 _ a]
  have rd' : (rX_bits (.Regidx 0)).run q = .ok 0 q := rfl
  by_cases ok : P
  · simp only [if_pos ok]
    refine ⟨tick (c := c) (i := 32) (t := phase c q 312) 16 (by decide) rfl
      (by decide) h.2 h.1.stable 36 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),
      (f.phaseAt 312).atPC 312⟩
    · intro op hit;cases hit
    · have staged : q.regs.get? .PC = some (Offset c.g.d.b.entry 32) :=
        (read_put_other _ _ _ _ (by decide)).trans h.2
      have delta : Offset c.g.d.b.entry 32 + sign_extend (m := 64) (280 : BitVec 13) =
          Offset c.g.d.b.entry 312 := by
        change c.g.d.b.entry + 32#64 + (280#64) = c.g.d.b.entry + 312#64
        bv_omega
      have permit := permit_jump q (Offset c.g.d.b.entry 312) (alignedCode c (by decide))
        (c.loaded.live q f.stable).2.1
      change (execute_BTYPE (280) (.Regidx 0) (.Regidx 9) .BEQ).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',beq_iff_eq,eq,ok,if_true,
        run_read q .PC _ staged,delta,permit]
      all_goals rfl
  · simp only [if_neg ok]
    refine ⟨tick (c := c) (i := 32) (t := q) 16 (by decide) rfl
      (by decide) h.2 h.1.stable 36 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),f.atPC 36⟩
    · intro op hit;cases hit
    · change (execute_BTYPE (280) (.Regidx 0) (.Regidx 9) .BEQ).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',beq_iff_eq,eq,ok,if_false]
      all_goals rfl


theorem startBlock (c : Call) :
    ∃ t, At c c.g.d.a.readByte (if c.g.d.a.requestSlots = 0 then 312 else 36) t ∧
      Registers c t .nonzero ∧ Route c c.g.s (events c.g.d.key .start) t := by
  obtain ⟨s,h,state,req,p⟩ := prologue c
  obtain ⟨p1,h1⟩ := run28 h state
  obtain ⟨p2,h2⟩ := run30 h1 (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
    Std.ExtDHashMap.get?_insert,req])
  obtain ⟨p3,h3⟩ := run32 (c.g.d.a.requestSlots = 0) h2 (x := BitVec.ofNat 64 c.g.d.key.g.slots)
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert]) (slotsEmpty c.g.d (slotLimit c.loaded.entry))
  refine ⟨_,h3,?_,.append p (p1.cons (p2.cons p3))⟩
  by_cases z : c.g.d.a.requestSlots = 0 <;>
    simp (config := {decide := true}) [Registers,z,phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,req]
end Quic.HistoryReserve.RVBody
