import Proofs.QuicCheckEventRISCV64Sizes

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

theorem maskCheck (w : Address) : w &&& 7#64 = 0#64 ↔ w.toNat % 8 = 0 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_and]
  exact Iff.of_eq (congrArg (· = 0) (Nat.and_two_pow_sub_one_eq_mod w.toNat 3))

theorem shiftCheck (w : Address) : w >>> (62 : Nat) = 0#64 ↔ w.toNat < 2^62 := by
  rw [← BitVec.toNat_inj, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  change w.toNat / 4611686018427387904 = 0 ↔ _
  omega

theorem jump26 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 26))
    {x : Address} (left : s.regs.get? .x6 = some x) :
    Route c s [ev c.g.d.a 26] (jumped c s 30 214 (decide (x ≠ 0))) := by
  let q := phase c s 30
  have f := h.kept.phaseAt 30
  have rd : (rX_bits (.Regidx 6)).run q = .ok x q := by
    have got : q.regs.get? .x6 = some x := (read_put_other _ _ _ _ (by decide)).trans left
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x6 _ got]
  have rd' : (rX_bits (.Regidx 0)).run q = .ok 0 q := by rfl
  by_cases ok : x ≠ 0
  · rw [jumped,decide_eq_true ok,if_pos rfl]
    refine tick (i := 26) (t := phase c q 214) 8 (by decide) rfl (by decide) pc h.kept.st
      30 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    have staged : q.regs.get? .PC = some (atByte c.g.d.a.entry 26) :=
      (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : atByte c.g.d.a.entry 26 + sign_extend (m := 64) (188 : BitVec 13) =
        atByte c.g.d.a.entry 214 := by
      change c.g.d.a.entry+26#64+188#64 = c.g.d.a.entry+214#64;bv_omega
    have permit := permit_jump q (atByte c.g.d.a.entry 214) (alignedCode c (by decide))
      (c.grants.controls q f.st).2.2.2.2.1
    change (execute_BTYPE 188 (.Regidx 0) (.Regidx 6) .BNE).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    have ne : ¬ x = 0#64 := ok
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ne,
      run_read q .PC _ staged,Functions.not]
    erw [delta]
    exact permit
  · rw [jumped,decide_eq_false ok,if_neg (by decide : ¬ false = true)]
    refine tick (i := 26) (t := q) 8 (by decide) rfl (by decide) pc h.kept.st
      30 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    change (execute_BTYPE 188 (.Regidx 0) (.Regidx 6) .BNE).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    have eq : x = 0#64 := Classical.byContradiction ok
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,eq,RETIRE_SUCCESS,Functions.not]

theorem checkAligned (c : Call) :
    Branch model c (blocks c.g.d.a) (At c) .aligned
      (if (field c 0).toNat % 8 = 0 then (.test .fits) else (.last .bad)) := by
  intro s h
  obtain ⟨fit,avail,sz⟩ := h.fact
  let q := write c s 26 .x6 ((field c 0) &&& 7)
  have mid := op22 h.toLive h.pc sz
  have ready : Live c q := h.toLive.writeReg 26 .x6 ((field c 0) &&& 7) (by simp [scratch]) (by decide)
  have v : q.regs.get? .x6 = some ((field c 0) &&& 7) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have last := jump26 ready (read_put _ _ _) v
  have live := ready.jumpedAt 30 214 (decide (((field c 0) &&& 7) ≠ 0))
  refine ⟨_,mid.append last,live,?_,?_⟩
  · by_cases ok : (field c 0).toNat % 8 = 0
    · have good := (maskCheck _).mpr ok
      simp [ok,jumped,good,setReg,read_put];try rfl
    · have fail := mt (maskCheck _).mp ok
      simp [ok,jumped,fail,setReg,read_put];try rfl
  · by_cases ok : (field c 0).toNat % 8 = 0 <;> simp (disch := decide)
      [Fact,ok,jumped,maskCheck,q,write,phase,setReg,read_put,read_put_other,fit,avail,sz]

theorem jump206 (h : Live c s) (pc : s.regs.get? .PC = some (atByte c.g.d.a.entry 206))
    {x : Address} (left : s.regs.get? .x5 = some x) :
    Route c s [ev c.g.d.a 206] (jumped c s 210 214 (decide (x ≠ 0))) := by
  let q := phase c s 210
  have f := h.kept.phaseAt 210
  have rd : (rX_bits (.Regidx 5)).run q = .ok x q := by
    have got : q.regs.get? .x5 = some x := (read_put_other _ _ _ _ (by decide)).trans left
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ .x5 _ got]
  have rd' : (rX_bits (.Regidx 0)).run q = .ok 0 q := by rfl
  by_cases ok : x ≠ 0
  · rw [jumped,decide_eq_true ok,if_pos rfl]
    refine tick (i := 206) (t := phase c q 214) 62 (by decide) rfl (by decide) pc h.kept.st
      210 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    have staged : q.regs.get? .PC = some (atByte c.g.d.a.entry 206) :=
      (read_put_other _ _ _ _ (by decide)).trans pc
    have delta : atByte c.g.d.a.entry 206 + sign_extend (m := 64) (8 : BitVec 13) =
        atByte c.g.d.a.entry 214 := by
      change c.g.d.a.entry+206#64+8#64 = c.g.d.a.entry+214#64;bv_omega
    have permit := permit_jump q (atByte c.g.d.a.entry 214) (alignedCode c (by decide))
      (c.grants.controls q f.st).2.2.2.2.1
    change (execute_BTYPE 8 (.Regidx 0) (.Regidx 5) .BNE).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    have ne : ¬ x = 0#64 := ok
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,ne,
      run_read q .PC _ staged,Functions.not]
    erw [delta]
    exact permit
  · rw [jumped,decide_eq_false ok,if_neg (by decide : ¬ false = true)]
    refine tick (i := 206) (t := q) 62 (by decide) rfl (by decide) pc h.kept.st
      210 (by decide +kernel) _ rfl (fun _ _ bad => by cases bad) (fun _ _ bad => by cases bad)
      ?_ (read_put _ _ _)
    change (execute_BTYPE 8 (.Regidx 0) (.Regidx 5) .BNE).run q = _
    simp only [execute_BTYPE,run_bind,run_pure,rd,rd']
    have eq : x = 0#64 := Classical.byContradiction ok
    simp [zopz0zI_u,zopz0zKzJ_u,Sail.BitVec.toNatInt,eq,RETIRE_SUCCESS,Functions.not]

theorem checkBadCode (c : Call) :
    Branch model c (blocks c.g.d.a) (At c) .badCode
      (if (field c 24).toNat < 2^62 then (.last .good) else (.last .bad)) := by
  intro s h
  have fit : 32 ≤ c.g.d.a.count := h.fact
  have first := read198 h.toLive h.pc (by omega)
  let t := write c s 202 .x5 (field c 24)
  have g : Live c t := h.toLive.writeReg 202 .x5 (field c 24) (by simp [scratch]) (by decide)
  have here : t.regs.get? .PC = some (atByte c.g.d.a.entry 202) := by
    exact read_put _ _ _
  have sz : t.regs.get? .x5 = some ((field c 24)) := (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  let q := write c t 206 .x5 ((field c 24) >>> 62)
  have mid := op202 g here sz
  have ready : Live c q := g.writeReg 206 .x5 ((field c 24) >>> 62) (by simp [scratch]) (by decide)
  have v : q.regs.get? .x5 = some ((field c 24) >>> 62) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have last := jump206 ready (read_put _ _ _) v
  have live := ready.jumpedAt 210 214 (decide (((field c 24) >>> 62) ≠ 0))
  refine ⟨_,first.append (mid.append last),live,?_,?_⟩
  · by_cases ok : (field c 24).toNat < 2^62
    · have good := (shiftCheck _).mpr ok
      simp [ok,jumped,good,setReg,read_put];try rfl
    · have fail := mt (shiftCheck _).mp ok
      simp [ok,jumped,fail,setReg,read_put];try rfl
  · by_cases ok : (field c 24).toNat < 2^62 <;> simp (disch := decide)
      [Fact,ok,jumped,shiftCheck,q,write,phase,setReg,read_put,read_put_other]

end Quic.CheckEvent.RVBody
