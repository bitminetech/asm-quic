import Expected.QuicHistoryReserveRISCV64
import Proofs.QuicHistoryReserveBaseline
import Proofs.QuicHistoryReserveRISCV64Descriptor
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

theorem run86 {data : Bytes} {x y : Address} (h : At c data 86 s)
    (ptr : s.regs.get? .x21 = some x) (rhs : s.regs.get? .x22 = some y) :
    let t := setReg (setReg (phase c s 90) .x7 (x-y)) .PC (Offset c.g.d.b.entry 90)
    Route c s [cpu c.g.d.key 86 []] t ∧ At c data 90 t := by
  let q := phase c s 90
  have get : q.regs.get? .x21 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 21)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x21 _ get]
  refine ⟨tick (c := c) (i := 86) (t := setReg q .x7 (x-y)) 31 (by decide) rfl
    (by decide) h.2 h.1.stable 90 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · have b : q.regs.get? .x22 = some y := (read_put_other _ _ _ _ (by decide)).trans rhs
    have rd' : (rX_bits (.Regidx 22)).run q = .ok y q := by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x22 _ b]
    change (execute_RTYPE (.Regidx 22) (.Regidx 21) (.Regidx 7) .SUB).run q = _
    simp only [execute_RTYPE,run_bind,run_pure,rd,rd']
    rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 90).set .x7 (x-y) (by simp [scratch,saved]) (by decide)).atPC 90

theorem run90 {data : Bytes} {x y : Address} (P : Prop) [Decidable P] (h : At c data 90 s)
    (left : s.regs.get? .x7 = some x) (right : s.regs.get? .x9 = some y) (eq : y.toNat ≤ x.toNat ↔ P) :
    let pc := if P then 312 else 94
    let q := phase c s 94
    let t := setReg (if P then phase c q 312 else q) .PC (Offset c.g.d.b.entry pc)
    Route c s [cpu c.g.d.key 90 []] t ∧ At c data pc t := by
  let q := phase c s 94
  have f := h.1.phaseAt 94
  have a : q.regs.get? .x7 = some x := (read_put_other _ _ _ _ (by decide)).trans left
  have b : q.regs.get? .x9 = some y := (read_put_other _ _ _ _ (by decide)).trans right
  have rd : (rX_bits (.Regidx 7)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x7 _ a]
  have rd' : (rX_bits (.Regidx 9)).run q = .ok y q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x9 _ b]
  have ge : zopz0zKzJ_u x y = true ↔ P := by
    rw [← eq];simp [zopz0zKzJ_u,Sail.BitVec.toNatInt] <;> omega
  by_cases ok : P
  · simp only [if_pos ok]
    refine ⟨tick (c := c) (i := 90) (t := phase c q 312) 32 (by decide) rfl
      (by decide) h.2 h.1.stable 94 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),
      (f.phaseAt 312).atPC 312⟩
    · intro op hit;cases hit
    · have staged : q.regs.get? .PC = some (Offset c.g.d.b.entry 90) :=
        (read_put_other _ _ _ _ (by decide)).trans h.2
      have delta : Offset c.g.d.b.entry 90 + sign_extend (m := 64) (222 : BitVec 13) =
          Offset c.g.d.b.entry 312 := by
        change c.g.d.b.entry + 90#64 + (222#64) = c.g.d.b.entry + 312#64
        bv_omega
      have permit := permit_jump q (Offset c.g.d.b.entry 312) (alignedCode c (by decide))
        (c.loaded.live q f.stable).2.1
      change (execute_BTYPE (222) (.Regidx 9) (.Regidx 7) .BGEU).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',ge.mpr ok,if_true,
        run_read q .PC _ staged,delta,permit]
      all_goals rfl
  · simp only [if_neg ok]
    refine ⟨tick (c := c) (i := 90) (t := q) 32 (by decide) rfl
      (by decide) h.2 h.1.stable 94 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),f.atPC 94⟩
    · intro op hit;cases hit
    · change (execute_BTYPE (222) (.Regidx 9) (.Regidx 7) .BGEU).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',Bool.eq_false_iff.mpr (mt ge.mp ok),Bool.false_eq_true,if_false]
      all_goals rfl

local instance (a : Input) : Decidable (pressure a) := by unfold pressure;infer_instance

theorem checkRoom (h : Invariant c .bounded c.g.d.a.readByte s) :
    ∃ t, At c c.g.d.a.readByte (if ¬ pressure c.g.d.a then 312 else 94) t ∧
      Registers c t .pressure ∧ Route c s (events c.g.d.key .trailer) t := by
  obtain ⟨a,ha,ra,first⟩ := pointers h
  obtain ⟨b,hb,regs,read⟩ := readDescriptor ha ra
  obtain ⟨state,slots,ptr,old,cap,len,conn,sent⟩ := regs
  obtain ⟨sub,hq⟩ := run86 hb cap len
  obtain ⟨last,ht⟩ := run90 (¬ pressure c.g.d.a) hq
    (by exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,slots]) (pressureTest c.g.d (slotLimit c.loaded.entry))
  have path := Route.append first (Route.append read (sub.cons last))
  refine ⟨_,ht,?_,path⟩
  by_cases ok : pressure c.g.d.a <;>
    simp (config := {decide := true}) [Registers,ok,phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,state,slots,ptr,old,cap,len,conn,sent]

theorem room (fits : ¬ pressure c.g.d.a)
    (h : Invariant c .bounded c.g.d.a.readByte s) :
    Reaches c s .trailer .success c.g.d.a.readByte := by
  obtain ⟨t,ht,_,path⟩ := checkRoom h
  rw [if_pos fits] at ht
  exact finishBlock ⟨ht.1,ht.2,trivial⟩ path trivial

theorem full (tight : pressure c.g.d.a)
    (h : Invariant c .bounded c.g.d.a.readByte s) :
    Reaches c s .trailer .pressure c.g.d.a.readByte := by
  obtain ⟨t,ht,rt,path⟩ := checkRoom h
  rw [if_neg (fun no => no tight)] at ht
  exact finishBlock ⟨ht.1,ht.2,rt⟩ path trivial
end Quic.HistoryReserve.RVBody
