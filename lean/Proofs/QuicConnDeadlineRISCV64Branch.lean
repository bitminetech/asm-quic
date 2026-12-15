import Proofs.QuicCloseTimerRISCV64SuffixSteps
import Proofs.QuicConnDeadlineRISCV64Prepared
import Proofs.QuicConnDeadlineGrants
noncomputable section
namespace Quic.ConnDeadline.RVBody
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
set_option maxHeartbeats 4800000
variable {c : Call} {s t u : RAMMachine} {es : List Obs}


open Quic.CloseTimer.RISCV64 (executeBranch branchCond add_immediate wordRegs)
open Sail.ConcurrencyInterfaceV1.PreSail
set_option linter.unusedSimpArgs false

theorem loadWord (c : Call) (st : stable c.g s)
    (imm : BitVec 12) (rs : regidx) (rd : regidx) (pointer : Address)
    (source : (rX_bits rs).run s = .ok pointer s)
    (scope : canRead c.g (pointer+sign_extend (m := 64) imm) 8)
    (align : (pointer+sign_extend (m := 64) imm).toNat % 8 = 0)
    (dest : (wX_bits rd (mappedBytes (mapping c.g s) (pointer+sign_extend (m := 64) imm) 8)).run s =
      .ok () t) :
    (execute_LOAD imm rs rd false 8).run s = .ok (.Retire_Success ()) t := by
  obtain ⟨ram,unmasked,_⟩ := c.grants.loads s st _ 8 scope
  obtain ⟨status, mode, atStatus, mp, translation⟩ := c.grants.translation s st
  have user := (c.grants.controls s st).2.2.2.1
  have access := registerWordRead rs source unmasked status mode atStatus mp user translation ram align
  have width : ((PreSail.assert (8 ≤b LeanRV64D.Functions.xlen_bytes)
      "extensions/I/base_insts.sail:289.28-289.29") : SailM Unit).run s = .ok () s := rfl
  simp only [execute_LOAD, run_bind, width]
  erw [access]
  change (wX_bits _ (extend_value false _) >>= fun _ => pure RETIRE_SUCCESS).run s = _
  rw [show ∀ v : Address, extend_value false v = v from
    fun v => by simp [extend_value, sign_extend, Sail.BitVec.signExtend]]
  simp only [run_bind, dest, run_pure, RETIRE_SUCCESS]



theorem testBranch {prior lhs rhs : Address} {i j fall taken : Nat} {rs : regidx} {imm : BitVec 13}
    (k : Flow c s (atByte c.g.d.entry i) prior)
    (hj : j < sites.length) (off : sites[j].offset = i)
    (site : i ∈ Linked.offsets .linuxRV)
    (inc : i + (if isRVC (halfword i) then 2 else 4) = fall)
    (dec : sites[j].decoded = .BTYPE (imm,rs,.Regidx 5,.BNE))
    (empty : ∀ pc s, observe pc i s = (pc,Option.none,Option.none))
    (jump : atByte c.g.d.entry i + sign_extend (m := 64) imm = atByte c.g.d.entry taken)
    (valid : taken ∈ Linked.offsets .linuxRV)
    (left : s.regs.get? .x5 = some lhs)
    (right : (rX_bits rs).run (phase c s fall) = .ok rhs (phase c s fall)) :
    ∃ t, Route c s [ev c.g.d i] t ∧ Flow c t
      (if lhs = rhs then atByte c.g.d.entry fall else atByte c.g.d.entry taken) prior ∧
      t.regs.get? .x10 = s.regs.get? .x10 := by
  let q := phase c s fall
  have pq : q.regs.get? .PC = some (atByte c.g.d.entry i) :=
    (read_put_other _ _ _ _ (by decide)).trans k.pc
  have aq := k.mem.phaseAt fall
  have l : (rX_bits (.Regidx 5)).run q = .ok lhs q := by
    have x : q.regs.get? .x5 = some lhs := (read_put_other _ _ _ _ (by decide)).trans left
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ x]
  have zca := (c.grants.controls q aq.st).2.2.2.2.2.2.1
  have effect := executeBranch q _ imm _ _ _ _ pq l right
    (by rw [jump];exact alignedCode c valid) zca .BNE (by simp)
  rw [jump] at effect
  by_cases e : lhs = rhs
  · simp only [branchCond,e,bne_self_eq_false,Bool.false_eq_true,if_false] at effect
    rw [if_pos e]
    refine ⟨_,tick (i := i) (t := q) j hj off site k.pc k.mem.st fall inc (atByte c.g.d.entry fall)
      (empty _ _) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      (by rw [dec];exact effect) (read_put _ _ _),
      ⟨carry k.toPreserved (aq.set .PC _ (by simp [scratch,ScratchRegister])) rfl ?_ ?_ ?_,
        read_put _ _ _,?_,k.current⟩,?_⟩
    all_goals simp (disch := decide) only [q,phase,setReg,read_put_other,k.sp]
  · have b : (lhs != rhs) = true := by simp [e]
    simp only [branchCond,b,if_true] at effect
    rw [if_neg e]
    refine ⟨_,tick (i := i) (t := setReg q .nextPC (atByte c.g.d.entry taken))
      j hj off site k.pc k.mem.st fall inc (atByte c.g.d.entry taken)
      (empty _ _) (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      (by rw [dec];exact effect) (read_put _ _ _),
      ⟨carry k.toPreserved ((aq.phaseAt taken).set .PC _ (by simp [scratch,ScratchRegister])) rfl ?_ ?_ ?_,
        read_put _ _ _,?_,k.current⟩,?_⟩
    all_goals simp (disch := decide) only [q,phase,setReg,read_put_other,k.sp]


theorem stateCheck {prior : Address} (k : Flow c s (c.g.d.entry+16) prior) :
    ∃ t, Route c s ((block c.g.d.toArgs 8).drop 8) t ∧
      Flow c t (if c.g.d.t.state = 5 then c.g.d.entry+26 else c.g.d.entry+38) prior := by
  let q := phase c s 20
  let u := write c s 20 .x5 c.g.d.t.state
  have ptr : q.regs.get? .x9 = some c.g.d.conn := (read_put_other _ _ _ _ (by decide)).trans k.conn
  have rd : (rX_bits (.Regidx 9)).run q = .ok c.g.d.conn q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ ptr]
  have fit : c.g.d.readable (c.g.d.conn+8) 8 :=
    .inl (portion c.grants.loans.conn (i := 8) (n := 8) (by change 8+8 ≤ 2520;decide)).2
  have al : (c.g.d.conn+8).toNat % 8 = 0 :=
    aligned c.grants.loans.conn c.grants.loans.alignment.1 (i := 8) (by change 8+8 ≤ 2520;decide) (by decide)
  have got : mappedBytes (mapping c.g q) (c.g.d.conn+8) 8 = c.g.d.t.state :=
    congrArg Timers.state (timers k).symm
  have x : Route c s [(c.g.d.entry+16,some (c.g.d.conn+8,8),none)] u := by
    refine tick (i := 16) (t := setReg q .x5 c.g.d.t.state) 8 (by decide) rfl
      (by decide) k.pc k.mem.st 20 (by decide +kernel) _ ?_ ?_ (fun _ _ bad => by cases bad)
      ?_ ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
    · unfold observe reg;rw [k.conn];rfl
    · intro a n eq;cases eq;exact fit
    · exact loadWord c (k.mem.phaseAt 20).st 8 _ (.Regidx 5) _ rd ⟨rfl,al,.inl fit⟩ al
        (by change (wX_bits _ (mappedBytes (mapping c.g q) (c.g.d.conn+8) 8)).run q = _
            rw [got];rfl)
  have ku : Kept c u := ((k.mem.phaseAt _).set .x5 _ (by simp [scratch,ScratchRegister])).set .PC _
      (by simp [scratch,ScratchRegister])
  have pu : u.regs.get? .PC = some (atByte c.g.d.entry 20) := read_put _ _ _
  let w := write c u 22 .x6 (5)
  have y : Route c u [ev c.g.d 20] w ∧ Kept c w := by
    refine quiet (j := 9) (op := .C_LI (5,.Regidx 6))
      (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
      (by simp [scratch,ScratchRegister]) pu ku ?_
    exact add_immediate 5 (.Regidx 0) (.Regidx 6) 0 rfl rfl
  have kw : Flow c w (atByte c.g.d.entry 22) prior := by
    refine ⟨carry k.toPreserved y.2 rfl ?_ ?_ ?_,read_put _ _ _,?_,k.current⟩
    all_goals simp (disch := decide) only [w,u,write,phase,setReg,read_put_other,k.sp]
  have lhs : w.regs.get? .x5 = some (c.g.d.t.state) := by
    simp (disch := decide) only [w,u,write,phase,setReg,read_put_other,read_put]
  have rhs : (rX_bits (.Regidx 6)).run (phase c w 26) = .ok 5 (phase c w 26) := by
    have ptr6 : (phase c w 26).regs.get? .x6 = some 5 := by
      simp (disch := decide) only [w,write,phase,setReg,read_put_other,read_put]
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ ptr6]
  obtain ⟨t,z,kt,zero⟩ := testBranch (j := 10) (imm := 16) (taken := 38)
    kw (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
    (by unfold atByte;rw [BitVec.add_assoc];rfl) (by decide) lhs rhs
  refine ⟨t,.append x (.append y.1 z),kt⟩


theorem handshakeCheck {prior : Address} (k : Back c s (c.g.d.entry+114) prior) :
    ∃ t, Route c s (block c.g.d.toArgs 10) t ∧
      Back c t (if c.g.d.t.flags &&& 16 = 0 then c.g.d.entry+126 else c.g.d.entry+160) prior := by
  let q := phase c s 118
  let u := write c s 118 .x5 c.g.d.t.flags
  have ptr : q.regs.get? .x9 = some c.g.d.conn := (read_put_other _ _ _ _ (by decide)).trans k.conn
  have rd : (rX_bits (.Regidx 9)).run q = .ok c.g.d.conn q := by
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ ptr]
  have fit : c.g.d.readable (c.g.d.conn+72) 8 :=
    .inl (portion c.grants.loans.conn (i := 72) (n := 8) (by change 72+8 ≤ 2520;decide)).2
  have al : (c.g.d.conn+72).toNat % 8 = 0 :=
    aligned c.grants.loans.conn c.grants.loans.alignment.1 (i := 72) (by change 72+8 ≤ 2520;decide) (by decide)
  have got : mappedBytes (mapping c.g q) (c.g.d.conn+72) 8 = c.g.d.t.flags :=
    congrArg Timers.flags (timers k.toFlow).symm
  have x : Route c s [(c.g.d.entry+114,some (c.g.d.conn+72,8),none)] u := by
    refine tick (i := 114) (t := setReg q .x5 c.g.d.t.flags) 37 (by decide) rfl
      (by decide) k.pc k.mem.st 118 (by decide +kernel) _ ?_ ?_ (fun _ _ bad => by cases bad)
      ?_ ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))
    · unfold observe reg;rw [k.conn];rfl
    · intro a n eq;cases eq;exact fit
    · exact loadWord c (k.mem.phaseAt 118).st 72 _ (.Regidx 5) _ rd ⟨rfl,al,.inl fit⟩ al
        (by change (wX_bits _ (mappedBytes (mapping c.g q) (c.g.d.conn+72) 8)).run q = _
            rw [got];rfl)
  have ku : Kept c u := ((k.mem.phaseAt _).set .x5 _ (by simp [scratch,ScratchRegister])).set .PC _
      (by simp [scratch,ScratchRegister])
  have pu : u.regs.get? .PC = some (atByte c.g.d.entry 118) := read_put _ _ _
  let w := write c u 122 .x5 (c.g.d.t.flags &&& 16)
  have y : Route c u [ev c.g.d 118] w ∧ Kept c w := by
    refine quiet (j := 38) (op := .ITYPE (16,.Regidx 5,.Regidx 5,.ANDI))
      (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
      (by simp [scratch,ScratchRegister]) pu ku ?_
    let p := phase c u 122
    have ptr5 : p.regs.get? .x5 = some c.g.d.t.flags := by
      simp (disch := decide) only [p,u,write,phase,setReg,read_put_other,read_put]
    have rd5 : (rX_bits (.Regidx 5)).run p = .ok c.g.d.t.flags p := by
      simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ ptr5]
    change (execute_ITYPE 16 (.Regidx 5) (.Regidx 5) .ANDI).run p = _
    simp only [execute_ITYPE,run_bind,rd5,run_pure]
    rfl
  have kw : Flow c w (atByte c.g.d.entry 122) prior := by
    refine ⟨carry k.toPreserved y.2 rfl ?_ ?_ ?_,read_put _ _ _,?_,k.current⟩
    all_goals simp (disch := decide) only [w,u,write,phase,setReg,read_put_other,k.sp]
  have lhs : w.regs.get? .x5 = some (c.g.d.t.flags &&& 16) := by
    simp (disch := decide) only [w,u,write,phase,setReg,read_put_other,read_put]
  have rhs : (rX_bits (.Regidx 0)).run (phase c w 126) = .ok 0 (phase c w 126) := by
    rfl
  obtain ⟨t,z,kt,zero⟩ := testBranch (j := 39) (imm := 38) (taken := 160)
    kw (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
    (by unfold atByte;rw [BitVec.add_assoc];rfl) (by decide) lhs rhs
  refine ⟨t,.append x (.append y.1 z),⟨kt,zero.trans ?_⟩⟩
  simp (disch := decide) only [w,u,write,phase,setReg,read_put_other,k.zero]

end Quic.ConnDeadline.RVBody
