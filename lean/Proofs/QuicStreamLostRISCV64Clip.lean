import Proofs.QuicStreamLostCut
import Proofs.QuicStreamLostRISCV64Retry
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
set_option linter.unusedSimpArgs false

theorem run76 {data : Bytes} {x y : Address} (P : Prop) [Decidable P] (h : At c data 76 s)
    (left : s.regs.get? .x19 = some x) (right : s.regs.get? .x5 = some y) (eq : y.toNat ≤ x.toNat ↔ P) :
    let pc := if P then 82 else 80
    let q := phase c s 80
    let t := setReg (if P then phase c q 82 else q) .PC (Offset c.g.d.b.entry pc)
    Tracked c s [cpu c.g.d.key 76 []] t ∧ At c data pc t := by
  let q := phase c s 80
  have f := h.1.phaseAt 80
  have a : q.regs.get? .x19 = some x := (read_put_other _ _ _ _ (by decide)).trans left
  have b : q.regs.get? .x5 = some y := (read_put_other _ _ _ _ (by decide)).trans right
  have rd : (rX_bits (.Regidx 19)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x19 _ a]
  have rd' : (rX_bits (.Regidx 5)).run q = .ok y q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ b]
  have ge : zopz0zKzJ_u x y = true ↔ P := by
    rw [← eq];simp [zopz0zKzJ_u,Sail.BitVec.toNatInt] <;> omega
  by_cases ok : P
  · simp only [if_pos ok]
    refine ⟨tick (c := c) (i := 76) (t := phase c q 82)
    ((phase_present c s 80).trans (phase_present c q 82)) 28 (by decide) rfl
      (by decide) h.2 h.1.stable 80 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),
      (f.phaseAt 82).atPC 82⟩
    · intro op hit;cases hit
    · have staged : q.regs.get? .PC = some (Offset c.g.d.b.entry 76) :=
        (read_put_other _ _ _ _ (by decide)).trans h.2
      have delta : Offset c.g.d.b.entry 76 + sign_extend (m := 64) (6 : BitVec 13) =
          Offset c.g.d.b.entry 82 := by
        change c.g.d.b.entry + 76#64 + (6#64) = c.g.d.b.entry + 82#64
        bv_omega
      have permit := permit_jump q (Offset c.g.d.b.entry 82) (alignedCode c (by decide))
        (c.loaded.live q f.stable).2.1
      change (execute_BTYPE (6) (.Regidx 5) (.Regidx 19) .BGEU).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',ge.mpr ok,if_true,
        run_read q .PC _ staged,delta,permit]
      all_goals rfl
  · simp only [if_neg ok]
    refine ⟨tick (c := c) (i := 76) (t := q)
    (phase_present c s 80) 28 (by decide) rfl
      (by decide) h.2 h.1.stable 80 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),f.atPC 80⟩
    · intro op hit;cases hit
    · change (execute_BTYPE (6) (.Regidx 5) (.Regidx 19) .BGEU).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',Bool.eq_false_iff.mpr (mt ge.mp ok),Bool.false_eq_true,if_false]
      all_goals rfl


theorem run80 {data : Bytes} {x : Address} (h : At c data 80 s)
    (ptr : s.regs.get? .x5 = some x) :
    let t := setReg (setReg (phase c s 82) .x19 x) .PC (Offset c.g.d.b.entry 82)
    Tracked c s [cpu c.g.d.key 80 []] t ∧ At c data 82 t := by
  let q := phase c s 82
  have get : q.regs.get? .x5 = some x := (read_put_other _ _ _ _ (by decide)).trans ptr
  have rd : (rX_bits (.Regidx 5)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ get]
  refine ⟨tick (c := c) (i := 80) (t := setReg q .x19 x)
    ((phase_present c s 82).trans (Quic.HeapFree.RISCV64.present_put _ _ _)) 29 (by decide) rfl
    (by decide) h.2 h.1.stable 82 (by decide +kernel) _ rfl ?_ ?_ ?_,?_⟩
  · intro op hit;cases hit
  · have z : (rX_bits (.Regidx 0)).run q = .ok (0#64) q := rfl
    change (execute_RTYPE (.Regidx 5) (.Regidx 0) (.Regidx 19) .ADD).run q = _
    simp only [execute_RTYPE,run_bind,run_pure,rd,z]
    erw [BitVec.zero_add]
    rfl
  · exact (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  · exact ((h.1.phaseAt 82).set .x19 x (by simp [scratch,saved]) (by decide)).atPC 82


theorem run82 {data : Bytes} {x y : Address} (P : Prop) [Decidable P] (h : At c data 82 s)
    (left : s.regs.get? .x19 = some x) (right : s.regs.get? .x20 = some y) (eq : y.toNat ≤ x.toNat ↔ P) :
    let pc := if P then 104 else 86
    let q := phase c s 86
    let t := setReg (if P then phase c q 104 else q) .PC (Offset c.g.d.b.entry pc)
    Tracked c s [cpu c.g.d.key 82 []] t ∧ At c data pc t := by
  let q := phase c s 86
  have f := h.1.phaseAt 86
  have a : q.regs.get? .x19 = some x := (read_put_other _ _ _ _ (by decide)).trans left
  have b : q.regs.get? .x20 = some y := (read_put_other _ _ _ _ (by decide)).trans right
  have rd : (rX_bits (.Regidx 19)).run q = .ok x q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x19 _ a]
  have rd' : (rX_bits (.Regidx 20)).run q = .ok y q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x20 _ b]
  have ge : zopz0zKzJ_u x y = true ↔ P := by
    rw [← eq];simp [zopz0zKzJ_u,Sail.BitVec.toNatInt] <;> omega
  by_cases ok : P
  · simp only [if_pos ok]
    refine ⟨tick (c := c) (i := 82) (t := phase c q 104)
    ((phase_present c s 86).trans (phase_present c q 104)) 30 (by decide) rfl
      (by decide) h.2 h.1.stable 86 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),
      (f.phaseAt 104).atPC 104⟩
    · intro op hit;cases hit
    · have staged : q.regs.get? .PC = some (Offset c.g.d.b.entry 82) :=
        (read_put_other _ _ _ _ (by decide)).trans h.2
      have delta : Offset c.g.d.b.entry 82 + sign_extend (m := 64) (22 : BitVec 13) =
          Offset c.g.d.b.entry 104 := by
        change c.g.d.b.entry + 82#64 + (22#64) = c.g.d.b.entry + 104#64
        bv_omega
      have permit := permit_jump q (Offset c.g.d.b.entry 104) (alignedCode c (by decide))
        (c.loaded.live q f.stable).2.1
      change (execute_BTYPE (22) (.Regidx 20) (.Regidx 19) .BGEU).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',ge.mpr ok,if_true,
        run_read q .PC _ staged,delta,permit]
      all_goals rfl
  · simp only [if_neg ok]
    refine ⟨tick (c := c) (i := 82) (t := q)
    (phase_present c s 86) 30 (by decide) rfl
      (by decide) h.2 h.1.stable 86 (by decide +kernel) _ rfl ?_ ?_ (read_put _ _ _),f.atPC 86⟩
    · intro op hit;cases hit
    · change (execute_BTYPE (22) (.Regidx 20) (.Regidx 19) .BGEU).run q = _
      simp only [execute_BTYPE,run_bind,run_pure,rd,rd',Bool.eq_false_iff.mpr (mt ge.mp ok),Bool.false_eq_true,if_false]
      all_goals rfl


structure Clipped (c : Call) (s : RAMMachine) : Prop where
  state : s.regs.get? .x18 = some c.g.d.b.state
  first : s.regs.get? .x19 = some c.g.d.start
  stop : s.regs.get? .x20 = some c.g.d.q.stop
  zero : s.regs.get? .x10 = some 0

theorem clipPick (h : At c c.g.d.marked 72 s) (g : Inputs c s) :
    ∃ t, At c c.g.d.marked 82 t ∧ Clipped c t ∧
      Tracked c s ([cpu c.g.d.key 72 [(.read,Offset c.g.d.b.state 112,8)],cpu c.g.d.key 76 []] ++
        (if c.g.d.q.first < c.g.d.s.acknowledged then [cpu c.g.d.key 80 []] else [])) t := by
  obtain ⟨p,hp⟩ := run72 h g.state
  have test : c.g.d.s.acknowledged.toNat ≤ c.g.d.q.first.toNat ↔
      ¬ c.g.d.q.first < c.g.d.s.acknowledged := by simp [BitVec.lt_def]
  obtain ⟨q,hq⟩ := run76 _ hp (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,g.state,g.first,g.stop,g.zero]) (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,g.state,g.first,g.stop,g.zero]) test
  by_cases small : c.g.d.q.first < c.g.d.s.acknowledged
  · simp only [small,not_true_eq_false,if_false] at q hq
    obtain ⟨r,hr⟩ := run80 (x := c.g.d.s.acknowledged) hq (by simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,g.state,g.first,g.stop,g.zero])
    rw [if_pos small]
    refine ⟨_,hr,?_,p.cons (q.cons r)⟩
    constructor <;> simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,g.state,g.first,g.stop,g.zero,Data.chosen,small]
  · simp only [small,not_false_eq_true,if_true] at q hq
    rw [if_neg small]
    refine ⟨_,hq,?_,p.cons q⟩
    constructor <;> simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,g.state,g.first,g.stop,g.zero,Data.chosen,small]

theorem clipBlock (h : At c c.g.d.marked 72 s) (g : Inputs c s) (live : c.g.d.key.reset = false) :
    ∃ t, At c c.g.d.marked (if c.g.d.key.needed = false then 104 else 86) t ∧
      Clipped c t ∧ Tracked c s (clipEvents c.g.d.key) t := by
  obtain ⟨u,hp,b,p⟩ := clipPick h g
  obtain ⟨q,hq⟩ := run82 _ hp b.first b.stop (c.g.d.skipTest live)
  refine ⟨_,hq,?_,p.append q⟩
  by_cases skip : c.g.d.key.needed = false <;>
    constructor <;> simp (config := {decide := true}) [phase,setReg,Quic.RISCV64.LinuxRAM.put,
      Std.ExtDHashMap.get?_insert,b.state,b.first,b.stop,b.zero,skip]

end Quic.StreamLoss.RVBody
