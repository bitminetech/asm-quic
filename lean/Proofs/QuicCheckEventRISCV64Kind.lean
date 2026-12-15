import Proofs.QuicCheckEventRISCV64Compare

noncomputable section
namespace Quic.CheckEvent.RVBody
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead)
open Quic.Baseline (Region)
open Quic.HeapAlloc.Registered (inside)
open Quic.Lookup (atByte Holds Within disp member)
open Quic.Slot.Registered (Obs Agrees)
open Quic.SetLossTimer.RFC9002 (Prefix First)
open Quic.StreamLoss.RVBody (executeBody Site)
set_option maxRecDepth 23000
set_option maxHeartbeats 2200000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}


set_option linter.unusedSimpArgs false
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.CloseTimer.RISCV64 (add_immediate)
theorem jump40 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 40))
    {x y : Address} (left : s.regs.get? .x5 = some x) (right : s.regs.get? .x6 = some y) :
    Route c s [ev c.g.d.a 40] (jumped c s 44 82 (decide (x = y))) := by
  let q := phase c s 44
  have f := h.kept.phaseAt 44
  have rd : (rX_bits (.Regidx 5)).run q = .ok x q := by
    have got : q.regs.get? .x5 = some x := (read_put_other _ _ _ _ (by decide)).trans left
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ got]
  have rd' : (rX_bits (.Regidx 6)).run q = .ok y q := by
    have got : q.regs.get? .x6 = some y := (read_put_other _ _ _ _ (by decide)).trans right
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x6 _ got]
  by_cases ok : x = y
  · rw [jumped,decide_eq_true ok,if_pos rfl]
    refine tick (i := 40) (t := phase c q 82) 12 (by decide) rfl (by decide) pc h.kept.st
      44 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    have staged : q.regs.get? .PC = some (atByte c.g.d.a.entry 40) :=
      (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : atByte c.g.d.a.entry 40 + sign_extend (m := 64) (42 : BitVec 13) =
        atByte c.g.d.a.entry 82 := by
      change c.g.d.a.entry+40#64+42#64 = c.g.d.a.entry+82#64;bv_omega
    have permit := permit_jump q (atByte c.g.d.a.entry 82) (alignedCode c (by decide))
      (c.grants.controls q f.st).2.2.2.2.1
    change (execute_BTYPE 42 (.Regidx 6) (.Regidx 5) .BEQ).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,
      run_read q .PC _ staged,Functions.not]
    erw [delta]
    exact permit
  · rw [jumped,decide_eq_false ok,if_neg (by decide : ¬ false = true)]
    refine tick (i := 40) (t := q) 12 (by decide) rfl (by decide) pc h.kept.st
      44 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    change (execute_BTYPE 42 (.Regidx 6) (.Regidx 5) .BEQ).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,RETIRE_SUCCESS,Functions.not]

theorem cmp38 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 38)) {x : Address} (lhs : s.regs.get? .x5 = some (x)) :
    Route c s [ev c.g.d.a 38,ev c.g.d.a 40]
      (jumped c (write c s 40 .x6 1) 44 82 (decide (x = 1))) := by
  let q := write c s 40 .x6 1
  have first : Route c s [ev c.g.d.a 38] q ∧ Kept c q := by
    refine quiet (i := 38) (j := 11) (fall := 40) (r := .x6) (op := .C_LI (1, .Regidx 6))
      (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
      (by simp [scratch]) pc h.kept ?_
    exact add_immediate 1 (.Regidx 0) (.Regidx 6) 0 (by rfl) (by rfl)
  have live := h.writeReg 40 .x6 1 (by simp [scratch]) (by decide)
  have l : q.regs.get? .x5 = some x := by
    simp (disch := decide) only [q,write,phase,setReg,read_put_other,lhs]
  have rhs : q.regs.get? .x6 = some 1 := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  exact first.1.append (jump40 live (read_put _ _ _) l rhs)

theorem jump46 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 46))
    {x y : Address} (left : s.regs.get? .x5 = some x) (right : s.regs.get? .x6 = some y) :
    Route c s [ev c.g.d.a 46] (jumped c s 50 118 (decide (x = y))) := by
  let q := phase c s 50
  have f := h.kept.phaseAt 50
  have rd : (rX_bits (.Regidx 5)).run q = .ok x q := by
    have got : q.regs.get? .x5 = some x := (read_put_other _ _ _ _ (by decide)).trans left
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ got]
  have rd' : (rX_bits (.Regidx 6)).run q = .ok y q := by
    have got : q.regs.get? .x6 = some y := (read_put_other _ _ _ _ (by decide)).trans right
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x6 _ got]
  by_cases ok : x = y
  · rw [jumped,decide_eq_true ok,if_pos rfl]
    refine tick (i := 46) (t := phase c q 118) 14 (by decide) rfl (by decide) pc h.kept.st
      50 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    have staged : q.regs.get? .PC = some (atByte c.g.d.a.entry 46) :=
      (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : atByte c.g.d.a.entry 46 + sign_extend (m := 64) (72 : BitVec 13) =
        atByte c.g.d.a.entry 118 := by
      change c.g.d.a.entry+46#64+72#64 = c.g.d.a.entry+118#64;bv_omega
    have permit := permit_jump q (atByte c.g.d.a.entry 118) (alignedCode c (by decide))
      (c.grants.controls q f.st).2.2.2.2.1
    change (execute_BTYPE 72 (.Regidx 6) (.Regidx 5) .BEQ).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,
      run_read q .PC _ staged,Functions.not]
    erw [delta]
    exact permit
  · rw [jumped,decide_eq_false ok,if_neg (by decide : ¬ false = true)]
    refine tick (i := 46) (t := q) 14 (by decide) rfl (by decide) pc h.kept.st
      50 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    change (execute_BTYPE 72 (.Regidx 6) (.Regidx 5) .BEQ).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,RETIRE_SUCCESS,Functions.not]

theorem cmp44 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 44)) {x : Address} (lhs : s.regs.get? .x5 = some (x)) :
    Route c s [ev c.g.d.a 44,ev c.g.d.a 46]
      (jumped c (write c s 46 .x6 2) 50 118 (decide (x = 2))) := by
  let q := write c s 46 .x6 2
  have first : Route c s [ev c.g.d.a 44] q ∧ Kept c q := by
    refine quiet (i := 44) (j := 13) (fall := 46) (r := .x6) (op := .C_LI (2, .Regidx 6))
      (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
      (by simp [scratch]) pc h.kept ?_
    exact add_immediate 2 (.Regidx 0) (.Regidx 6) 0 (by rfl) (by rfl)
  have live := h.writeReg 46 .x6 2 (by simp [scratch]) (by decide)
  have l : q.regs.get? .x5 = some x := by
    simp (disch := decide) only [q,write,phase,setReg,read_put_other,lhs]
  have rhs : q.regs.get? .x6 = some 2 := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  exact first.1.append (jump46 live (read_put _ _ _) l rhs)

theorem jump52 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 52))
    {x y : Address} (left : s.regs.get? .x5 = some x) (right : s.regs.get? .x6 = some y) :
    Route c s [ev c.g.d.a 52] (jumped c s 56 150 (decide (x = y))) := by
  let q := phase c s 56
  have f := h.kept.phaseAt 56
  have rd : (rX_bits (.Regidx 5)).run q = .ok x q := by
    have got : q.regs.get? .x5 = some x := (read_put_other _ _ _ _ (by decide)).trans left
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ got]
  have rd' : (rX_bits (.Regidx 6)).run q = .ok y q := by
    have got : q.regs.get? .x6 = some y := (read_put_other _ _ _ _ (by decide)).trans right
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x6 _ got]
  by_cases ok : x = y
  · rw [jumped,decide_eq_true ok,if_pos rfl]
    refine tick (i := 52) (t := phase c q 150) 16 (by decide) rfl (by decide) pc h.kept.st
      56 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    have staged : q.regs.get? .PC = some (atByte c.g.d.a.entry 52) :=
      (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : atByte c.g.d.a.entry 52 + sign_extend (m := 64) (98 : BitVec 13) =
        atByte c.g.d.a.entry 150 := by
      change c.g.d.a.entry+52#64+98#64 = c.g.d.a.entry+150#64;bv_omega
    have permit := permit_jump q (atByte c.g.d.a.entry 150) (alignedCode c (by decide))
      (c.grants.controls q f.st).2.2.2.2.1
    change (execute_BTYPE 98 (.Regidx 6) (.Regidx 5) .BEQ).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,
      run_read q .PC _ staged,Functions.not]
    erw [delta]
    exact permit
  · rw [jumped,decide_eq_false ok,if_neg (by decide : ¬ false = true)]
    refine tick (i := 52) (t := q) 16 (by decide) rfl (by decide) pc h.kept.st
      56 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    change (execute_BTYPE 98 (.Regidx 6) (.Regidx 5) .BEQ).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,RETIRE_SUCCESS,Functions.not]

theorem cmp50 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 50)) {x : Address} (lhs : s.regs.get? .x5 = some (x)) :
    Route c s [ev c.g.d.a 50,ev c.g.d.a 52]
      (jumped c (write c s 52 .x6 3) 56 150 (decide (x = 3))) := by
  let q := write c s 52 .x6 3
  have first : Route c s [ev c.g.d.a 50] q ∧ Kept c q := by
    refine quiet (i := 50) (j := 15) (fall := 52) (r := .x6) (op := .C_LI (3, .Regidx 6))
      (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
      (by simp [scratch]) pc h.kept ?_
    exact add_immediate 3 (.Regidx 0) (.Regidx 6) 0 (by rfl) (by rfl)
  have live := h.writeReg 52 .x6 3 (by simp [scratch]) (by decide)
  have l : q.regs.get? .x5 = some x := by
    simp (disch := decide) only [q,write,phase,setReg,read_put_other,lhs]
  have rhs : q.regs.get? .x6 = some 3 := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  exact first.1.append (jump52 live (read_put _ _ _) l rhs)

theorem jump58 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 58))
    {x y : Address} (left : s.regs.get? .x5 = some x) (right : s.regs.get? .x6 = some y) :
    Route c s [ev c.g.d.a 58] (jumped c s 62 160 (decide (x = y))) := by
  let q := phase c s 62
  have f := h.kept.phaseAt 62
  have rd : (rX_bits (.Regidx 5)).run q = .ok x q := by
    have got : q.regs.get? .x5 = some x := (read_put_other _ _ _ _ (by decide)).trans left
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ got]
  have rd' : (rX_bits (.Regidx 6)).run q = .ok y q := by
    have got : q.regs.get? .x6 = some y := (read_put_other _ _ _ _ (by decide)).trans right
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x6 _ got]
  by_cases ok : x = y
  · rw [jumped,decide_eq_true ok,if_pos rfl]
    refine tick (i := 58) (t := phase c q 160) 18 (by decide) rfl (by decide) pc h.kept.st
      62 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    have staged : q.regs.get? .PC = some (atByte c.g.d.a.entry 58) :=
      (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : atByte c.g.d.a.entry 58 + sign_extend (m := 64) (102 : BitVec 13) =
        atByte c.g.d.a.entry 160 := by
      change c.g.d.a.entry+58#64+102#64 = c.g.d.a.entry+160#64;bv_omega
    have permit := permit_jump q (atByte c.g.d.a.entry 160) (alignedCode c (by decide))
      (c.grants.controls q f.st).2.2.2.2.1
    change (execute_BTYPE 102 (.Regidx 6) (.Regidx 5) .BEQ).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,
      run_read q .PC _ staged,Functions.not]
    erw [delta]
    exact permit
  · rw [jumped,decide_eq_false ok,if_neg (by decide : ¬ false = true)]
    refine tick (i := 58) (t := q) 18 (by decide) rfl (by decide) pc h.kept.st
      62 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    change (execute_BTYPE 102 (.Regidx 6) (.Regidx 5) .BEQ).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,RETIRE_SUCCESS,Functions.not]

theorem cmp56 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 56)) {x : Address} (lhs : s.regs.get? .x5 = some (x)) :
    Route c s [ev c.g.d.a 56,ev c.g.d.a 58]
      (jumped c (write c s 58 .x6 4) 62 160 (decide (x = 4))) := by
  let q := write c s 58 .x6 4
  have first : Route c s [ev c.g.d.a 56] q ∧ Kept c q := by
    refine quiet (i := 56) (j := 17) (fall := 58) (r := .x6) (op := .C_LI (4, .Regidx 6))
      (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
      (by simp [scratch]) pc h.kept ?_
    exact add_immediate 4 (.Regidx 0) (.Regidx 6) 0 (by rfl) (by rfl)
  have live := h.writeReg 58 .x6 4 (by simp [scratch]) (by decide)
  have l : q.regs.get? .x5 = some x := by
    simp (disch := decide) only [q,write,phase,setReg,read_put_other,lhs]
  have rhs : q.regs.get? .x6 = some 4 := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  exact first.1.append (jump58 live (read_put _ _ _) l rhs)

theorem jump64 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 64))
    {x y : Address} (left : s.regs.get? .x5 = some x) (right : s.regs.get? .x6 = some y) :
    Route c s [ev c.g.d.a 64] (jumped c s 68 182 (decide (x = y))) := by
  let q := phase c s 68
  have f := h.kept.phaseAt 68
  have rd : (rX_bits (.Regidx 5)).run q = .ok x q := by
    have got : q.regs.get? .x5 = some x := (read_put_other _ _ _ _ (by decide)).trans left
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ got]
  have rd' : (rX_bits (.Regidx 6)).run q = .ok y q := by
    have got : q.regs.get? .x6 = some y := (read_put_other _ _ _ _ (by decide)).trans right
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x6 _ got]
  by_cases ok : x = y
  · rw [jumped,decide_eq_true ok,if_pos rfl]
    refine tick (i := 64) (t := phase c q 182) 20 (by decide) rfl (by decide) pc h.kept.st
      68 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    have staged : q.regs.get? .PC = some (atByte c.g.d.a.entry 64) :=
      (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : atByte c.g.d.a.entry 64 + sign_extend (m := 64) (118 : BitVec 13) =
        atByte c.g.d.a.entry 182 := by
      change c.g.d.a.entry+64#64+118#64 = c.g.d.a.entry+182#64;bv_omega
    have permit := permit_jump q (atByte c.g.d.a.entry 182) (alignedCode c (by decide))
      (c.grants.controls q f.st).2.2.2.2.1
    change (execute_BTYPE 118 (.Regidx 6) (.Regidx 5) .BEQ).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,
      run_read q .PC _ staged,Functions.not]
    erw [delta]
    exact permit
  · rw [jumped,decide_eq_false ok,if_neg (by decide : ¬ false = true)]
    refine tick (i := 64) (t := q) 20 (by decide) rfl (by decide) pc h.kept.st
      68 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    change (execute_BTYPE 118 (.Regidx 6) (.Regidx 5) .BEQ).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,RETIRE_SUCCESS,Functions.not]

theorem cmp62 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 62)) {x : Address} (lhs : s.regs.get? .x5 = some (x)) :
    Route c s [ev c.g.d.a 62,ev c.g.d.a 64]
      (jumped c (write c s 64 .x6 5) 68 182 (decide (x = 5))) := by
  let q := write c s 64 .x6 5
  have first : Route c s [ev c.g.d.a 62] q ∧ Kept c q := by
    refine quiet (i := 62) (j := 19) (fall := 64) (r := .x6) (op := .C_LI (5, .Regidx 6))
      (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
      (by simp [scratch]) pc h.kept ?_
    exact add_immediate 5 (.Regidx 0) (.Regidx 6) 0 (by rfl) (by rfl)
  have live := h.writeReg 64 .x6 5 (by simp [scratch]) (by decide)
  have l : q.regs.get? .x5 = some x := by
    simp (disch := decide) only [q,write,phase,setReg,read_put_other,lhs]
  have rhs : q.regs.get? .x6 = some 5 := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  exact first.1.append (jump64 live (read_put _ _ _) l rhs)

theorem jump70 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 70))
    {x y : Address} (left : s.regs.get? .x5 = some x) (right : s.regs.get? .x6 = some y) :
    Route c s [ev c.g.d.a 70] (jumped c s 74 190 (decide (x = y))) := by
  let q := phase c s 74
  have f := h.kept.phaseAt 74
  have rd : (rX_bits (.Regidx 5)).run q = .ok x q := by
    have got : q.regs.get? .x5 = some x := (read_put_other _ _ _ _ (by decide)).trans left
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ got]
  have rd' : (rX_bits (.Regidx 6)).run q = .ok y q := by
    have got : q.regs.get? .x6 = some y := (read_put_other _ _ _ _ (by decide)).trans right
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x6 _ got]
  by_cases ok : x = y
  · rw [jumped,decide_eq_true ok,if_pos rfl]
    refine tick (i := 70) (t := phase c q 190) 22 (by decide) rfl (by decide) pc h.kept.st
      74 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    have staged : q.regs.get? .PC = some (atByte c.g.d.a.entry 70) :=
      (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : atByte c.g.d.a.entry 70 + sign_extend (m := 64) (120 : BitVec 13) =
        atByte c.g.d.a.entry 190 := by
      change c.g.d.a.entry+70#64+120#64 = c.g.d.a.entry+190#64;bv_omega
    have permit := permit_jump q (atByte c.g.d.a.entry 190) (alignedCode c (by decide))
      (c.grants.controls q f.st).2.2.2.2.1
    change (execute_BTYPE 120 (.Regidx 6) (.Regidx 5) .BEQ).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,
      run_read q .PC _ staged,Functions.not]
    erw [delta]
    exact permit
  · rw [jumped,decide_eq_false ok,if_neg (by decide : ¬ false = true)]
    refine tick (i := 70) (t := q) 22 (by decide) rfl (by decide) pc h.kept.st
      74 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    change (execute_BTYPE 120 (.Regidx 6) (.Regidx 5) .BEQ).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,RETIRE_SUCCESS,Functions.not]

theorem cmp68 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 68)) {x : Address} (lhs : s.regs.get? .x5 = some (x)) :
    Route c s [ev c.g.d.a 68,ev c.g.d.a 70]
      (jumped c (write c s 70 .x6 6) 74 190 (decide (x = 6))) := by
  let q := write c s 70 .x6 6
  have first : Route c s [ev c.g.d.a 68] q ∧ Kept c q := by
    refine quiet (i := 68) (j := 21) (fall := 70) (r := .x6) (op := .C_LI (6, .Regidx 6))
      (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
      (by simp [scratch]) pc h.kept ?_
    exact add_immediate 6 (.Regidx 0) (.Regidx 6) 0 (by rfl) (by rfl)
  have live := h.writeReg 70 .x6 6 (by simp [scratch]) (by decide)
  have l : q.regs.get? .x5 = some x := by
    simp (disch := decide) only [q,write,phase,setReg,read_put_other,lhs]
  have rhs : q.regs.get? .x6 = some 6 := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  exact first.1.append (jump70 live (read_put _ _ _) l rhs)

theorem jump76 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 76))
    {x y : Address} (left : s.regs.get? .x5 = some x) (right : s.regs.get? .x6 = some y) :
    Route c s [ev c.g.d.a 76] (jumped c s 80 190 (decide (x = y))) := by
  let q := phase c s 80
  have f := h.kept.phaseAt 80
  have rd : (rX_bits (.Regidx 5)).run q = .ok x q := by
    have got : q.regs.get? .x5 = some x := (read_put_other _ _ _ _ (by decide)).trans left
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ got]
  have rd' : (rX_bits (.Regidx 6)).run q = .ok y q := by
    have got : q.regs.get? .x6 = some y := (read_put_other _ _ _ _ (by decide)).trans right
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x6 _ got]
  by_cases ok : x = y
  · rw [jumped,decide_eq_true ok,if_pos rfl]
    refine tick (i := 76) (t := phase c q 190) 24 (by decide) rfl (by decide) pc h.kept.st
      80 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    have staged : q.regs.get? .PC = some (atByte c.g.d.a.entry 76) :=
      (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : atByte c.g.d.a.entry 76 + sign_extend (m := 64) (114 : BitVec 13) =
        atByte c.g.d.a.entry 190 := by
      change c.g.d.a.entry+76#64+114#64 = c.g.d.a.entry+190#64;bv_omega
    have permit := permit_jump q (atByte c.g.d.a.entry 190) (alignedCode c (by decide))
      (c.grants.controls q f.st).2.2.2.2.1
    change (execute_BTYPE 114 (.Regidx 6) (.Regidx 5) .BEQ).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,
      run_read q .PC _ staged,Functions.not]
    erw [delta]
    exact permit
  · rw [jumped,decide_eq_false ok,if_neg (by decide : ¬ false = true)]
    refine tick (i := 76) (t := q) 24 (by decide) rfl (by decide) pc h.kept.st
      80 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    change (execute_BTYPE 114 (.Regidx 6) (.Regidx 5) .BEQ).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,RETIRE_SUCCESS,Functions.not]

theorem cmp74 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 74)) {x : Address} (lhs : s.regs.get? .x5 = some (x)) :
    Route c s [ev c.g.d.a 74,ev c.g.d.a 76]
      (jumped c (write c s 76 .x6 7) 80 190 (decide (x = 7))) := by
  let q := write c s 76 .x6 7
  have first : Route c s [ev c.g.d.a 74] q ∧ Kept c q := by
    refine quiet (i := 74) (j := 23) (fall := 76) (r := .x6) (op := .C_LI (7, .Regidx 6))
      (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
      (by simp [scratch]) pc h.kept ?_
    exact add_immediate 7 (.Regidx 0) (.Regidx 6) 0 (by rfl) (by rfl)
  have live := h.writeReg 76 .x6 7 (by simp [scratch]) (by decide)
  have l : q.regs.get? .x5 = some x := by
    simp (disch := decide) only [q,write,phase,setReg,read_put_other,lhs]
  have rhs : q.regs.get? .x6 = some 7 := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  exact first.1.append (jump76 live (read_put _ _ _) l rhs)

theorem jump86 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 86))
    {x y : Address} (left : s.regs.get? .x28 = some x) (right : s.regs.get? .x6 = some y) :
    Route c s [ev c.g.d.a 86] (jumped c s 90 214 (decide (x.toNat < y.toNat))) := by
  let q := phase c s 90
  have f := h.kept.phaseAt 90
  have rd : (rX_bits (.Regidx 28)).run q = .ok x q := by
    have got : q.regs.get? .x28 = some x := (read_put_other _ _ _ _ (by decide)).trans left
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x28 _ got]
  have rd' : (rX_bits (.Regidx 6)).run q = .ok y q := by
    have got : q.regs.get? .x6 = some y := (read_put_other _ _ _ _ (by decide)).trans right
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x6 _ got]
  by_cases ok : x.toNat < y.toNat
  · rw [jumped,decide_eq_true ok,if_pos rfl]
    refine tick (i := 86) (t := phase c q 214) 27 (by decide) rfl (by decide) pc h.kept.st
      90 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    have staged : q.regs.get? .PC = some (atByte c.g.d.a.entry 86) :=
      (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : atByte c.g.d.a.entry 86 + sign_extend (m := 64) (128 : BitVec 13) =
        atByte c.g.d.a.entry 214 := by
      change c.g.d.a.entry+86#64+128#64 = c.g.d.a.entry+214#64;bv_omega
    have permit := permit_jump q (atByte c.g.d.a.entry 214) (alignedCode c (by decide))
      (c.grants.controls q f.st).2.2.2.2.1
    change (execute_BTYPE 128 (.Regidx 6) (.Regidx 28) .BLTU).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,
      run_read q .PC _ staged,Functions.not]
    erw [delta]
    exact permit
  · rw [jumped,decide_eq_false ok,if_neg (by decide : ¬ false = true)]
    refine tick (i := 86) (t := q) 27 (by decide) rfl (by decide) pc h.kept.st
      90 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    change (execute_BTYPE 128 (.Regidx 6) (.Regidx 28) .BLTU).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,RETIRE_SUCCESS,Functions.not]

theorem cmp82 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 82)) {x : Address} (lhs : s.regs.get? .x28 = some (x)) :
    Route c s [ev c.g.d.a 82,ev c.g.d.a 86]
      (jumped c (write c s 86 .x6 64) 90 214 (decide (x.toNat < 64))) := by
  let q := write c s 86 .x6 64
  have first : Route c s [ev c.g.d.a 82] q ∧ Kept c q := by
    refine quiet (i := 82) (j := 26) (fall := 86) (r := .x6) (op := .ITYPE (64, .Regidx 0, .Regidx 6, .ADDI))
      (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
      (by simp [scratch]) pc h.kept ?_
    exact add_immediate 64 (.Regidx 0) (.Regidx 6) 0 (by rfl) (by rfl)
  have live := h.writeReg 86 .x6 64 (by simp [scratch]) (by decide)
  have l : q.regs.get? .x28 = some x := by
    simp (disch := decide) only [q,write,phase,setReg,read_put_other,lhs]
  have rhs : q.regs.get? .x6 = some 64 := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  exact first.1.append (jump86 live (read_put _ _ _) l rhs)

theorem jump122 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 122))
    {x y : Address} (left : s.regs.get? .x28 = some x) (right : s.regs.get? .x6 = some y) :
    Route c s [ev c.g.d.a 122] (jumped c s 126 214 (decide (x ≠ y))) := by
  let q := phase c s 126
  have f := h.kept.phaseAt 126
  have rd : (rX_bits (.Regidx 28)).run q = .ok x q := by
    have got : q.regs.get? .x28 = some x := (read_put_other _ _ _ _ (by decide)).trans left
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x28 _ got]
  have rd' : (rX_bits (.Regidx 6)).run q = .ok y q := by
    have got : q.regs.get? .x6 = some y := (read_put_other _ _ _ _ (by decide)).trans right
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x6 _ got]
  by_cases ok : x ≠ y
  · rw [jumped,decide_eq_true ok,if_pos rfl]
    refine tick (i := 122) (t := phase c q 214) 38 (by decide) rfl (by decide) pc h.kept.st
      126 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    have staged : q.regs.get? .PC = some (atByte c.g.d.a.entry 122) :=
      (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : atByte c.g.d.a.entry 122 + sign_extend (m := 64) (92 : BitVec 13) =
        atByte c.g.d.a.entry 214 := by
      change c.g.d.a.entry+122#64+92#64 = c.g.d.a.entry+214#64;bv_omega
    have permit := permit_jump q (atByte c.g.d.a.entry 214) (alignedCode c (by decide))
      (c.grants.controls q f.st).2.2.2.2.1
    change (execute_BTYPE 92 (.Regidx 6) (.Regidx 28) .BNE).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,
      run_read q .PC _ staged,Functions.not]
    erw [delta]
    exact permit
  · rw [jumped,decide_eq_false ok,if_neg (by decide : ¬ false = true)]
    refine tick (i := 122) (t := q) 38 (by decide) rfl (by decide) pc h.kept.st
      126 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    change (execute_BTYPE 92 (.Regidx 6) (.Regidx 28) .BNE).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,RETIRE_SUCCESS,Functions.not]

theorem cmp118 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 118)) {x : Address} (lhs : s.regs.get? .x28 = some (x)) :
    Route c s [ev c.g.d.a 118,ev c.g.d.a 122]
      (jumped c (write c s 122 .x6 120) 126 214 (decide (x ≠ 120))) := by
  let q := write c s 122 .x6 120
  have first : Route c s [ev c.g.d.a 118] q ∧ Kept c q := by
    refine quiet (i := 118) (j := 37) (fall := 122) (r := .x6) (op := .ITYPE (120, .Regidx 0, .Regidx 6, .ADDI))
      (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
      (by simp [scratch]) pc h.kept ?_
    exact add_immediate 120 (.Regidx 0) (.Regidx 6) 0 (by rfl) (by rfl)
  have live := h.writeReg 122 .x6 120 (by simp [scratch]) (by decide)
  have l : q.regs.get? .x28 = some x := by
    simp (disch := decide) only [q,write,phase,setReg,read_put_other,lhs]
  have rhs : q.regs.get? .x6 = some 120 := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  exact first.1.append (jump122 live (read_put _ _ _) l rhs)

theorem jump134 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 134))
    {x y : Address} (left : s.regs.get? .x6 = some x) (right : s.regs.get? .x5 = some y) :
    Route c s [ev c.g.d.a 134] (jumped c s 138 214 (decide (x.toNat < y.toNat))) := by
  let q := phase c s 138
  have f := h.kept.phaseAt 138
  have rd : (rX_bits (.Regidx 6)).run q = .ok x q := by
    have got : q.regs.get? .x6 = some x := (read_put_other _ _ _ _ (by decide)).trans left
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x6 _ got]
  have rd' : (rX_bits (.Regidx 5)).run q = .ok y q := by
    have got : q.regs.get? .x5 = some y := (read_put_other _ _ _ _ (by decide)).trans right
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ got]
  by_cases ok : x.toNat < y.toNat
  · rw [jumped,decide_eq_true ok,if_pos rfl]
    refine tick (i := 134) (t := phase c q 214) 41 (by decide) rfl (by decide) pc h.kept.st
      138 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    have staged : q.regs.get? .PC = some (atByte c.g.d.a.entry 134) :=
      (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : atByte c.g.d.a.entry 134 + sign_extend (m := 64) (80 : BitVec 13) =
        atByte c.g.d.a.entry 214 := by
      change c.g.d.a.entry+134#64+80#64 = c.g.d.a.entry+214#64;bv_omega
    have permit := permit_jump q (atByte c.g.d.a.entry 214) (alignedCode c (by decide))
      (c.grants.controls q f.st).2.2.2.2.1
    change (execute_BTYPE 80 (.Regidx 5) (.Regidx 6) .BLTU).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,
      run_read q .PC _ staged,Functions.not]
    erw [delta]
    exact permit
  · rw [jumped,decide_eq_false ok,if_neg (by decide : ¬ false = true)]
    refine tick (i := 134) (t := q) 41 (by decide) rfl (by decide) pc h.kept.st
      138 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    change (execute_BTYPE 80 (.Regidx 5) (.Regidx 6) .BLTU).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,RETIRE_SUCCESS,Functions.not]

theorem cmp130 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 130)) {x : Address} (lhs : s.regs.get? .x5 = some (x)) :
    Route c s [ev c.g.d.a 130,ev c.g.d.a 134]
      (jumped c (write c s 134 .x6 48) 138 214 (decide (48 < x.toNat))) := by
  let q := write c s 134 .x6 48
  have first : Route c s [ev c.g.d.a 130] q ∧ Kept c q := by
    refine quiet (i := 130) (j := 40) (fall := 134) (r := .x6) (op := .ITYPE (48, .Regidx 0, .Regidx 6, .ADDI))
      (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
      (by simp [scratch]) pc h.kept ?_
    exact add_immediate 48 (.Regidx 0) (.Regidx 6) 0 (by rfl) (by rfl)
  have live := h.writeReg 134 .x6 48 (by simp [scratch]) (by decide)
  have l : q.regs.get? .x5 = some x := by
    simp (disch := decide) only [q,write,phase,setReg,read_put_other,lhs]
  have rhs : q.regs.get? .x6 = some 48 := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  exact first.1.append (jump134 live (read_put _ _ _) rhs l)

theorem jump154 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 154))
    {x y : Address} (left : s.regs.get? .x28 = some x) (right : s.regs.get? .x6 = some y) :
    Route c s [ev c.g.d.a 154] (jumped c s 158 214 (decide (x ≠ y))) := by
  let q := phase c s 158
  have f := h.kept.phaseAt 158
  have rd : (rX_bits (.Regidx 28)).run q = .ok x q := by
    have got : q.regs.get? .x28 = some x := (read_put_other _ _ _ _ (by decide)).trans left
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x28 _ got]
  have rd' : (rX_bits (.Regidx 6)).run q = .ok y q := by
    have got : q.regs.get? .x6 = some y := (read_put_other _ _ _ _ (by decide)).trans right
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x6 _ got]
  by_cases ok : x ≠ y
  · rw [jumped,decide_eq_true ok,if_pos rfl]
    refine tick (i := 154) (t := phase c q 214) 47 (by decide) rfl (by decide) pc h.kept.st
      158 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    have staged : q.regs.get? .PC = some (atByte c.g.d.a.entry 154) :=
      (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : atByte c.g.d.a.entry 154 + sign_extend (m := 64) (60 : BitVec 13) =
        atByte c.g.d.a.entry 214 := by
      change c.g.d.a.entry+154#64+60#64 = c.g.d.a.entry+214#64;bv_omega
    have permit := permit_jump q (atByte c.g.d.a.entry 214) (alignedCode c (by decide))
      (c.grants.controls q f.st).2.2.2.2.1
    change (execute_BTYPE 60 (.Regidx 6) (.Regidx 28) .BNE).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,
      run_read q .PC _ staged,Functions.not]
    erw [delta]
    exact permit
  · rw [jumped,decide_eq_false ok,if_neg (by decide : ¬ false = true)]
    refine tick (i := 154) (t := q) 47 (by decide) rfl (by decide) pc h.kept.st
      158 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    change (execute_BTYPE 60 (.Regidx 6) (.Regidx 28) .BNE).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,RETIRE_SUCCESS,Functions.not]

theorem cmp150 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 150)) {x : Address} (lhs : s.regs.get? .x28 = some (x)) :
    Route c s [ev c.g.d.a 150,ev c.g.d.a 154]
      (jumped c (write c s 154 .x6 32) 158 214 (decide (x ≠ 32))) := by
  let q := write c s 154 .x6 32
  have first : Route c s [ev c.g.d.a 150] q ∧ Kept c q := by
    refine quiet (i := 150) (j := 46) (fall := 154) (r := .x6) (op := .ITYPE (32, .Regidx 0, .Regidx 6, .ADDI))
      (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
      (by simp [scratch]) pc h.kept ?_
    exact add_immediate 32 (.Regidx 0) (.Regidx 6) 0 (by rfl) (by rfl)
  have live := h.writeReg 154 .x6 32 (by simp [scratch]) (by decide)
  have l : q.regs.get? .x28 = some x := by
    simp (disch := decide) only [q,write,phase,setReg,read_put_other,lhs]
  have rhs : q.regs.get? .x6 = some 32 := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  exact first.1.append (jump154 live (read_put _ _ _) l rhs)

theorem jump164 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 164))
    {x y : Address} (left : s.regs.get? .x28 = some x) (right : s.regs.get? .x6 = some y) :
    Route c s [ev c.g.d.a 164] (jumped c s 168 214 (decide (x.toNat < y.toNat))) := by
  let q := phase c s 168
  have f := h.kept.phaseAt 168
  have rd : (rX_bits (.Regidx 28)).run q = .ok x q := by
    have got : q.regs.get? .x28 = some x := (read_put_other _ _ _ _ (by decide)).trans left
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x28 _ got]
  have rd' : (rX_bits (.Regidx 6)).run q = .ok y q := by
    have got : q.regs.get? .x6 = some y := (read_put_other _ _ _ _ (by decide)).trans right
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x6 _ got]
  by_cases ok : x.toNat < y.toNat
  · rw [jumped,decide_eq_true ok,if_pos rfl]
    refine tick (i := 164) (t := phase c q 214) 50 (by decide) rfl (by decide) pc h.kept.st
      168 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    have staged : q.regs.get? .PC = some (atByte c.g.d.a.entry 164) :=
      (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : atByte c.g.d.a.entry 164 + sign_extend (m := 64) (50 : BitVec 13) =
        atByte c.g.d.a.entry 214 := by
      change c.g.d.a.entry+164#64+50#64 = c.g.d.a.entry+214#64;bv_omega
    have permit := permit_jump q (atByte c.g.d.a.entry 214) (alignedCode c (by decide))
      (c.grants.controls q f.st).2.2.2.2.1
    change (execute_BTYPE 50 (.Regidx 6) (.Regidx 28) .BLTU).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,
      run_read q .PC _ staged,Functions.not]
    erw [delta]
    exact permit
  · rw [jumped,decide_eq_false ok,if_neg (by decide : ¬ false = true)]
    refine tick (i := 164) (t := q) 50 (by decide) rfl (by decide) pc h.kept.st
      168 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    change (execute_BTYPE 50 (.Regidx 6) (.Regidx 28) .BLTU).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,RETIRE_SUCCESS,Functions.not]

theorem cmp160 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 160)) {x : Address} (lhs : s.regs.get? .x28 = some (x)) :
    Route c s [ev c.g.d.a 160,ev c.g.d.a 164]
      (jumped c (write c s 164 .x6 32) 168 214 (decide (x.toNat < 32))) := by
  let q := write c s 164 .x6 32
  have first : Route c s [ev c.g.d.a 160] q ∧ Kept c q := by
    refine quiet (i := 160) (j := 49) (fall := 164) (r := .x6) (op := .ITYPE (32, .Regidx 0, .Regidx 6, .ADDI))
      (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
      (by simp [scratch]) pc h.kept ?_
    exact add_immediate 32 (.Regidx 0) (.Regidx 6) 0 (by rfl) (by rfl)
  have live := h.writeReg 164 .x6 32 (by simp [scratch]) (by decide)
  have l : q.regs.get? .x28 = some x := by
    simp (disch := decide) only [q,write,phase,setReg,read_put_other,lhs]
  have rhs : q.regs.get? .x6 = some 32 := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  exact first.1.append (jump164 live (read_put _ _ _) l rhs)

theorem jump184 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 184))
    {x y : Address} (left : s.regs.get? .x28 = some x) (right : s.regs.get? .x6 = some y) :
    Route c s [ev c.g.d.a 184] (jumped c s 188 214 (decide (x ≠ y))) := by
  let q := phase c s 188
  have f := h.kept.phaseAt 188
  have rd : (rX_bits (.Regidx 28)).run q = .ok x q := by
    have got : q.regs.get? .x28 = some x := (read_put_other _ _ _ _ (by decide)).trans left
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x28 _ got]
  have rd' : (rX_bits (.Regidx 6)).run q = .ok y q := by
    have got : q.regs.get? .x6 = some y := (read_put_other _ _ _ _ (by decide)).trans right
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x6 _ got]
  by_cases ok : x ≠ y
  · rw [jumped,decide_eq_true ok,if_pos rfl]
    refine tick (i := 184) (t := phase c q 214) 56 (by decide) rfl (by decide) pc h.kept.st
      188 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    have staged : q.regs.get? .PC = some (atByte c.g.d.a.entry 184) :=
      (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : atByte c.g.d.a.entry 184 + sign_extend (m := 64) (30 : BitVec 13) =
        atByte c.g.d.a.entry 214 := by
      change c.g.d.a.entry+184#64+30#64 = c.g.d.a.entry+214#64;bv_omega
    have permit := permit_jump q (atByte c.g.d.a.entry 214) (alignedCode c (by decide))
      (c.grants.controls q f.st).2.2.2.2.1
    change (execute_BTYPE 30 (.Regidx 6) (.Regidx 28) .BNE).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,
      run_read q .PC _ staged,Functions.not]
    erw [delta]
    exact permit
  · rw [jumped,decide_eq_false ok,if_neg (by decide : ¬ false = true)]
    refine tick (i := 184) (t := q) 56 (by decide) rfl (by decide) pc h.kept.st
      188 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    change (execute_BTYPE 30 (.Regidx 6) (.Regidx 28) .BNE).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,RETIRE_SUCCESS,Functions.not]

theorem cmp182 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 182)) {x : Address} (lhs : s.regs.get? .x28 = some (x)) :
    Route c s [ev c.g.d.a 182,ev c.g.d.a 184]
      (jumped c (write c s 184 .x6 24) 188 214 (decide (x ≠ 24))) := by
  let q := write c s 184 .x6 24
  have first : Route c s [ev c.g.d.a 182] q ∧ Kept c q := by
    refine quiet (i := 182) (j := 55) (fall := 184) (r := .x6) (op := .C_LI (24, .Regidx 6))
      (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
      (by simp [scratch]) pc h.kept ?_
    exact add_immediate 24 (.Regidx 0) (.Regidx 6) 0 (by rfl) (by rfl)
  have live := h.writeReg 184 .x6 24 (by simp [scratch]) (by decide)
  have l : q.regs.get? .x28 = some x := by
    simp (disch := decide) only [q,write,phase,setReg,read_put_other,lhs]
  have rhs : q.regs.get? .x6 = some 24 := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  exact first.1.append (jump184 live (read_put _ _ _) l rhs)

theorem jump194 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 194))
    {x y : Address} (left : s.regs.get? .x28 = some x) (right : s.regs.get? .x6 = some y) :
    Route c s [ev c.g.d.a 194] (jumped c s 198 214 (decide (x ≠ y))) := by
  let q := phase c s 198
  have f := h.kept.phaseAt 198
  have rd : (rX_bits (.Regidx 28)).run q = .ok x q := by
    have got : q.regs.get? .x28 = some x := (read_put_other _ _ _ _ (by decide)).trans left
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x28 _ got]
  have rd' : (rX_bits (.Regidx 6)).run q = .ok y q := by
    have got : q.regs.get? .x6 = some y := (read_put_other _ _ _ _ (by decide)).trans right
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x6 _ got]
  by_cases ok : x ≠ y
  · rw [jumped,decide_eq_true ok,if_pos rfl]
    refine tick (i := 194) (t := phase c q 214) 59 (by decide) rfl (by decide) pc h.kept.st
      198 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    have staged : q.regs.get? .PC = some (atByte c.g.d.a.entry 194) :=
      (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : atByte c.g.d.a.entry 194 + sign_extend (m := 64) (20 : BitVec 13) =
        atByte c.g.d.a.entry 214 := by
      change c.g.d.a.entry+194#64+20#64 = c.g.d.a.entry+214#64;bv_omega
    have permit := permit_jump q (atByte c.g.d.a.entry 214) (alignedCode c (by decide))
      (c.grants.controls q f.st).2.2.2.2.1
    change (execute_BTYPE 20 (.Regidx 6) (.Regidx 28) .BNE).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,
      run_read q .PC _ staged,Functions.not]
    erw [delta]
    exact permit
  · rw [jumped,decide_eq_false ok,if_neg (by decide : ¬ false = true)]
    refine tick (i := 194) (t := q) 59 (by decide) rfl (by decide) pc h.kept.st
      198 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    change (execute_BTYPE 20 (.Regidx 6) (.Regidx 28) .BNE).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ok,RETIRE_SUCCESS,Functions.not]

theorem cmp190 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 190)) {x : Address} (lhs : s.regs.get? .x28 = some (x)) :
    Route c s [ev c.g.d.a 190,ev c.g.d.a 194]
      (jumped c (write c s 194 .x6 32) 198 214 (decide (x ≠ 32))) := by
  let q := write c s 194 .x6 32
  have first : Route c s [ev c.g.d.a 190] q ∧ Kept c q := by
    refine quiet (i := 190) (j := 58) (fall := 194) (r := .x6) (op := .ITYPE (32, .Regidx 0, .Regidx 6, .ADDI))
      (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
      (by simp [scratch]) pc h.kept ?_
    exact add_immediate 32 (.Regidx 0) (.Regidx 6) 0 (by rfl) (by rfl)
  have live := h.writeReg 194 .x6 32 (by simp [scratch]) (by decide)
  have l : q.regs.get? .x28 = some x := by
    simp (disch := decide) only [q,write,phase,setReg,read_put_other,lhs]
  have rhs : q.regs.get? .x6 = some 32 := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  exact first.1.append (jump194 live (read_put _ _ _) l rhs)

end Quic.CheckEvent.RVBody
