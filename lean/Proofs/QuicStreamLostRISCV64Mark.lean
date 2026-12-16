import Proofs.QuicStreamLostRISCV64Reset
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
open HeapAlloc.RISCV64 (patch)

theorem run54 {data : Bytes} {x : Address} (P : Prop) [Decidable P] (h : At c data 54 s)
    (left : s.regs.get? .x13 = some x) (eq : x = 0 ↔ P) :
    let pc := if P then 72 else 56
    let q := phase c s 56
    let t := setReg (if P then phase c q 72 else q) .PC (Offset c.g.d.b.entry pc)
    Tracked c s [cpu c.g.d.key 54 []] t ∧ At c data pc t := by
  let q := phase c s 56
  have f := h.1.phaseAt 56
  have a : q.regs.get? .x13 = some x := (read_put_other _ _ _ _ (by decide)).trans left
  have rd : (rX_bits (.Regidx 13)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x13 _ a]
  have rd' : (rX_bits (.Regidx 0)).run q = .ok 0 q := rfl
  by_cases ok : P
  · simp only [if_pos ok]
    refine ⟨tick (c := c) (i := 54) (t := phase c q 72)
    ((phase_present c s 56).trans (phase_present c q 72)) 22 (by decide) rfl
      (by decide) h.2 h.1.stable 56 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),
      (f.phaseAt 72).atPC 72⟩
    · intro op hit;cases hit
    · have staged : q.regs.get? .PC = some (Offset c.g.d.b.entry 54) :=
        (read_put_other _ _ _ _ (by decide)).trans h.2
      have delta : Offset c.g.d.b.entry 54 + sign_extend (m := 64) (18 : BitVec 13) =
          Offset c.g.d.b.entry 72 := by
        change c.g.d.b.entry + 54#64 + (18#64) = c.g.d.b.entry + 72#64
        bv_omega
      have permit := permit_jump q (Offset c.g.d.b.entry 72) (alignedCode c (by decide))
        (c.loaded.live q f.stable).2.1
      change (execute_BTYPE (18) (.Regidx 0) (.Regidx 13) .BEQ).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',beq_iff_eq,eq,ok,if_true,
        run_read q .PC _ staged,delta,permit]
      all_goals rfl
  · simp only [if_neg ok]
    refine ⟨tick (c := c) (i := 54) (t := q)
    (phase_present c s 56) 22 (by decide) rfl
      (by decide) h.2 h.1.stable 56 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),f.atPC 56⟩
    · intro op hit;cases hit
    · change (execute_BTYPE (18) (.Regidx 0) (.Regidx 13) .BEQ).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',beq_iff_eq,eq,ok,if_false]
      all_goals rfl



theorem run60 {data : Bytes} {x : Address} (P : Prop) [Decidable P] (h : At c data 60 s)
    (left : s.regs.get? .x6 = some x) (eq : zopz0zI_s x 0 = true ↔ P) :
    let pc := if P then 72 else 64
    let q := phase c s 64
    let t := setReg (if P then phase c q 72 else q) .PC (Offset c.g.d.b.entry pc)
    Tracked c s [cpu c.g.d.key 60 []] t ∧ At c data pc t := by
  let q := phase c s 64
  have f := h.1.phaseAt 64
  have a : q.regs.get? .x6 = some x := (read_put_other _ _ _ _ (by decide)).trans left
  have rd : (rX_bits (.Regidx 6)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x6 _ a]
  have rd' : (rX_bits (.Regidx 0)).run q = .ok 0 q := rfl
  by_cases ok : P
  · simp only [if_pos ok]
    refine ⟨tick (c := c) (i := 60) (t := phase c q 72)
    ((phase_present c s 64).trans (phase_present c q 72)) 24 (by decide) rfl
      (by decide) h.2 h.1.stable 64 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),
      (f.phaseAt 72).atPC 72⟩
    · intro op hit;cases hit
    · have staged : q.regs.get? .PC = some (Offset c.g.d.b.entry 60) :=
        (read_put_other _ _ _ _ (by decide)).trans h.2
      have delta : Offset c.g.d.b.entry 60 + sign_extend (m := 64) (12 : BitVec 13) =
          Offset c.g.d.b.entry 72 := by
        change c.g.d.b.entry + 60#64 + (12#64) = c.g.d.b.entry + 72#64
        bv_omega
      have permit := permit_jump q (Offset c.g.d.b.entry 72) (alignedCode c (by decide))
        (c.loaded.live q f.stable).2.1
      change (execute_BTYPE (12) (.Regidx 0) (.Regidx 6) .BLT).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',eq,ok,if_true,
        run_read q .PC _ staged,delta,permit]
      all_goals rfl
  · simp only [if_neg ok]
    refine ⟨tick (c := c) (i := 60) (t := q)
    (phase_present c s 64) 24 (by decide) rfl
      (by decide) h.2 h.1.stable 64 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),f.atPC 64⟩
    · intro op hit;cases hit
    · change (execute_BTYPE (12) (.Regidx 0) (.Regidx 6) .BLT).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',eq,ok,if_false]
      all_goals rfl



theorem run64 (h : At c c.g.d.m 64 s) (flags : s.regs.get? .x5 = some c.g.d.s.flags) :
    let t := setReg (setReg (phase c s 68) .x5 (c.g.d.s.flags ||| 128)) .PC (Offset c.g.d.b.entry 68)
    Tracked c s [cpu c.g.d.key 64 []] t ∧ At c c.g.d.m 68 t := by
  let q := phase c s 68
  have get : q.regs.get? .x5 = some c.g.d.s.flags :=
    (read_put_other _ _ _ _ (by decide)).trans flags
  have rd : (rX_bits (.Regidx 5)).run q = .ok c.g.d.s.flags q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ get]
  refine ⟨tick (c := c) (i := 64) (t := setReg q .x5 (c.g.d.s.flags ||| 128))
    ((phase_present c s 68).trans (Quic.HeapFree.RISCV64.present_put _ _ _)) 25 (by decide) rfl
    (by decide) h.2 h.1.stable 68 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · change (execute_ITYPE 128 (.Regidx 5) (.Regidx 5) .ORI).run q = _
    simp only [execute_ITYPE,run_bind,rd,run_pure];rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 68).set .x5 _ (by simp [scratch]) (by decide)).atPC 68

theorem run68 (h : At c c.g.d.m 68 s) (g : Inputs c s)
    (value : s.regs.get? .x5 = some (c.g.d.s.flags ||| 128)) (yes : c.g.d.key.retry = true) :
    ∃ t, At c c.g.d.marked 72 t ∧ Inputs c t ∧ Tracked c s
      [cpu c.g.d.key 68 [(.write,Offset c.g.d.b.state 48,8)]] t := by
  let a := Offset c.g.d.b.state 48
  let q := phase c s 72
  let x := c.g.d.s.flags ||| 128
  let v := patch q (c.g.physical a) 8 x
  have ready := h.1.phaseAt 72
  have src : q.regs.get? .x5 = some x := (read_put_other _ _ _ _ (by decide)).trans value
  have dst : q.regs.get? .x18 = some c.g.d.b.state := (read_put_other _ _ _ _ (by decide)).trans g.state
  have rd : (rX_bits (.Regidx 5)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ src]
  have base : (rX_bits (.Regidx 18)).run q = .ok c.g.d.b.state q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x18 _ dst]
  have scope : canWrite c.g.d.b a 8 :=
    ⟨rfl,h.1.view.flagsAt.aligned,.inl (HeapAlloc.Registered.inside_offset
        c.g.d.valid.state (by decide : 48+8 ≤ 352) (by decide : 0 < 8))⟩
  have control := patchControl c q a x scope
  have view : View c c.g.d.marked 13 v := by
    unfold View v
    rw [putView c _ _ _ h.1.view.flagsAt.bound scope]
    exact ready.view.flags yes
  have rv : Ready c c.g.d.marked v :=
    ⟨view,ready.stable.extend (restrictFrame control),ready.frame.extend control,ready.sp⟩
  refine ⟨_,rv.atPC 72,?_,tick (c := c) (i := 68) (t := v)
    (store_present c s 72 rfl) 26 (by decide) rfl
    (by decide) h.2 h.1.stable 72 (by decide +kernel) _ ?_ ?_ ?_ ?_⟩
  · have eq : v.regs = q.regs := rfl
    constructor <;> simp (config := {decide := true}) [setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,eq,q,phase,g.state,g.first,g.stop,g.zero]
  · simp [observe,reg,g.state,Offset] <;> exact ⟨rfl,rfl⟩
  · intro op hit
    change op ∈ [(.write,a,8)] at hit
    rw [List.mem_singleton] at hit
    subst op;exact scope
  · have eq : c.g.d.b.state + sign_extend (m := 64) (48 : BitVec 12) = a := rfl
    have wr := storeWord c ready.stable 48 (.Regidx 18) (.Regidx 5) c.g.d.b.state x base rd
      (by rw [eq];exact scope) (by rw [eq];exact scope.2.1)
    rw [eq,show x.setWidth (8*8) = x from BitVec.setWidth_eq _] at wr
    exact wr
  · exact read_put _ _ _

theorem markBlock (h : At c c.g.d.m 64 s) (g : Inputs c s)
    (flags : s.regs.get? .x5 = some c.g.d.s.flags) (yes : c.g.d.key.retry = true) :
    ∃ t, At c c.g.d.marked 72 t ∧ Inputs c t ∧ Tracked c s (markEvents c.g.d.key) t := by
  obtain ⟨p,h'⟩ := run64 h flags
  obtain ⟨_,a,b,path⟩ := run68 h' (by
    constructor <;> simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,g.state,g.first,g.stop,g.zero])
    (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert]) yes
  exact ⟨_,a,b,p.cons path⟩

end Quic.StreamLoss.RVBody
