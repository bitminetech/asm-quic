import Proofs.QuicConnDeadlineRISCV64Branch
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


open Quic.CloseTimer.RISCV64 (add_immediate run_store_word wordRegs)
open Sail.ConcurrencyInterfaceV1.PreSail
set_option linter.unusedSimpArgs false

private theorem widthOfInt (x : Int) (small large : Nat) (dvd : (2 ^ small : Nat) ∣ 2 ^ large) :
    (BitVec.ofInt large x).setWidth small = BitVec.ofInt small x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofInt]
  have nonneg := Int.emod_nonneg x (show ((2 ^ large : Nat) : Int) ≠ 0 by
    exact_mod_cast (Nat.ne_of_gt (Nat.two_pow_pos large)))
  have smallDvd : ((2 ^ small : Nat) : Int) ∣ ((2 ^ large : Nat) : Int) := by
    obtain ⟨k, h⟩ := dvd
    exact ⟨k, by exact_mod_cast h⟩
  have key := congrArg Int.toNat (Int.emod_emod_of_dvd x smallDvd)
  rw [Int.toNat_emod (hx := nonneg) (hy := Int.natCast_nonneg _)] at key
  exact key

private theorem lowMul (v : Baseline.Address) :
    mult_to_bits_half .Signed .Signed v (1000 : Baseline.Address) .Low = v * 1000 := by
  change ((BitVec.ofInt 129 (v.toInt * (1000 : Baseline.Address).toInt)).extractLsb' 0 128).extractLsb' 0 64 = _
  simp only [← BitVec.setWidth_ushiftRight_eq_extractLsb, BitVec.ushiftRight_zero]
  rw [widthOfInt _ 128 129 (by decide), widthOfInt _ 64 128 (by decide), BitVec.ofInt_mul,
    BitVec.ofInt_toInt, BitVec.ofInt_toInt]

private theorem mul_stride_effect {s after : RAMMachine} (lhs rhs dst : regidx) (index : Baseline.Address)
    (cursor : (rX_bits lhs).run s = .ok index s)
    (stride : (rX_bits rhs).run s = .ok 1000 s)
    (written : (wX_bits dst (index * 1000)).run s = .ok () after) :
    (execute_MUL rhs lhs dst { result_part := .Low, signed_rs1 := .Signed, signed_rs2 := .Signed }).run s =
      .ok (.Retire_Success ()) after := by
  simp only [execute_MUL, run_bind, cursor, stride, run_pure]
  erw [lowMul, written]
  rfl

private theorem add_effect {s after : RAMMachine} (lhs rhs dst : regidx) (x y : Address)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s)
    (written : (wX_bits dst (x + y)).run s = .ok () after) :
    (execute_RTYPE rhs lhs dst .ADD).run s = .ok (.Retire_Success ()) after := by
  simp only [execute_RTYPE, run_bind, left, right, run_pure]
  erw [written]
  rfl


theorem calc0 (h : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.entry 126))
    (x18 : s.regs.get? .x18 = some (c.g.d.node))
    (read : mappedBytes (mapping c.g s) (c.g.d.node+104) 8 = c.g.d.t.handshakeMs)
    : Route c s [(c.g.d.entry+126,some (c.g.d.node+104,8),none)] (write c s 130 .x6 (c.g.d.t.handshakeMs)) ∧
      Kept c (write c s 130 .x6 (c.g.d.t.handshakeMs)) := by
  let q := phase c s 130
  have rd18 : (rX_bits (.Regidx 18)).run q = .ok (c.g.d.node) q := by
    have p : q.regs.get? .x18 = some (c.g.d.node) := (read_put_other _ _ _ _ (by decide)).trans x18
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ p]
  have fit : c.g.d.readable (c.g.d.node+104) 8 :=
    .inr (.inl (portion c.grants.loans.node (i := 104) (n := 8) (by change 104+8 ≤ 216;decide)).2)
  have al : (c.g.d.node+104).toNat % 8 = 0 :=
    aligned c.grants.loans.node c.grants.loans.alignment.2.1 (i := 104) (by change 104+8 ≤ 216;decide) (by decide)
  have addr : c.g.d.node + sign_extend (m := 64) (104 : BitVec 12) = c.g.d.node+104 := by
    rfl
  refine ⟨tick (i := 126) (t := setReg q .x6 c.g.d.t.handshakeMs) 40 (by decide) rfl
      (by decide) pc h.st 130 (by decide +kernel) _ ?_ ?_ (fun _ _ bad => by cases bad)
      ?_ ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)),
    ((h.phaseAt _).set .x6 _ (by simp [scratch,ScratchRegister])).set .PC _ (by simp [scratch,ScratchRegister])⟩
  · unfold observe reg;rw [x18];rfl
  · intro a n eq;cases eq;exact fit
  · exact loadWord c (h.phaseAt 130).st 104 _ (.Regidx 6) _ rd18
      (by rw [addr];exact ⟨rfl,al,.inl fit⟩) (by rw [addr];exact al)
      (by rw [addr]
          have got : mappedBytes (mapping c.g q) (c.g.d.node+104) 8 = c.g.d.t.handshakeMs := read
          rw [got];rfl)

theorem calc1 (h : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.entry 130))
    : Route c s [ev c.g.d 130] (write c s 134 .x7 (1000)) ∧
      Kept c (write c s 134 .x7 (1000)) := by
  let q := phase c s 134
  refine quiet (j := 41) (op := .ITYPE (1000,.Regidx 0,.Regidx 7,.ADDI))
    (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
    (by simp [scratch,ScratchRegister]) pc h ?_
  exact add_immediate 1000 (.Regidx 0) (.Regidx 7) 0 rfl rfl

theorem calc2 (h : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.entry 134))
    (x6 : s.regs.get? .x6 = some (c.g.d.t.handshakeMs))
    (x7 : s.regs.get? .x7 = some (1000))
    : Route c s [ev c.g.d 134] (write c s 138 .x6 (c.g.d.t.handshakeMs * 1000)) ∧
      Kept c (write c s 138 .x6 (c.g.d.t.handshakeMs * 1000)) := by
  let q := phase c s 138
  have rd6 : (rX_bits (.Regidx 6)).run q = .ok (c.g.d.t.handshakeMs) q := by
    have p : q.regs.get? .x6 = some (c.g.d.t.handshakeMs) := (read_put_other _ _ _ _ (by decide)).trans x6
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ p]
  have rd7 : (rX_bits (.Regidx 7)).run q = .ok (1000) q := by
    have p : q.regs.get? .x7 = some (1000) := (read_put_other _ _ _ _ (by decide)).trans x7
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ p]
  refine quiet (j := 42) (op := .MUL (.Regidx 7,.Regidx 6,.Regidx 6,⟨.Low,.Signed,.Signed⟩))
    (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
    (by simp [scratch,ScratchRegister]) pc h ?_
  exact mul_stride_effect _ _ (.Regidx 6) _ rd6 rd7 rfl

theorem calc3 (h : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.entry 138))
    (x9 : s.regs.get? .x9 = some (c.g.d.conn))
    : Route c s [ev c.g.d 138] (write c s 142 .x31 (c.g.d.conn+2047)) ∧
      Kept c (write c s 142 .x31 (c.g.d.conn+2047)) := by
  let q := phase c s 142
  have rd9 : (rX_bits (.Regidx 9)).run q = .ok (c.g.d.conn) q := by
    have p : q.regs.get? .x9 = some (c.g.d.conn) := (read_put_other _ _ _ _ (by decide)).trans x9
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ p]
  refine quiet (j := 43) (op := .ITYPE (2047,.Regidx 9,.Regidx 31,.ADDI))
    (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
    (by simp [scratch,ScratchRegister]) pc h ?_
  exact add_immediate 2047 _ (.Regidx 31) _ rd9 rfl

theorem calc4 (h : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.entry 142))
    (x31 : s.regs.get? .x31 = some (c.g.d.conn+2047))
    (read : mappedBytes (mapping c.g s) (c.g.d.conn+2328) 8 = c.g.d.t.start)
    : Route c s [(c.g.d.entry+142,some (c.g.d.conn+2328,8),none)] (write c s 146 .x7 (c.g.d.t.start)) ∧
      Kept c (write c s 146 .x7 (c.g.d.t.start)) := by
  let q := phase c s 146
  have rd31 : (rX_bits (.Regidx 31)).run q = .ok (c.g.d.conn+2047) q := by
    have p : q.regs.get? .x31 = some (c.g.d.conn+2047) := (read_put_other _ _ _ _ (by decide)).trans x31
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ p]
  have fit : c.g.d.readable (c.g.d.conn+2328) 8 :=
    .inl (portion c.grants.loans.conn (i := 2328) (n := 8) (by change 2328+8 ≤ 2520;decide)).2
  have al : (c.g.d.conn+2328).toNat % 8 = 0 :=
    aligned c.grants.loans.conn c.grants.loans.alignment.1 (i := 2328) (by change 2328+8 ≤ 2520;decide) (by decide)
  have addr : c.g.d.conn+2047 + sign_extend (m := 64) (281 : BitVec 12) = c.g.d.conn+2328 := by
    rw [BitVec.add_assoc];rfl
  refine ⟨tick (i := 142) (t := setReg q .x7 c.g.d.t.start) 44 (by decide) rfl
      (by decide) pc h.st 146 (by decide +kernel) _ ?_ ?_ (fun _ _ bad => by cases bad)
      ?_ ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)),
    ((h.phaseAt _).set .x7 _ (by simp [scratch,ScratchRegister])).set .PC _ (by simp [scratch,ScratchRegister])⟩
  · unfold observe reg;rw [x31];change (_,some (c.g.d.conn+2047+281,8),_) = _;rw [BitVec.add_assoc];rfl
  · intro a n eq;cases eq;exact fit
  · exact loadWord c (h.phaseAt 146).st 281 _ (.Regidx 7) _ rd31
      (by rw [addr];exact ⟨rfl,al,.inl fit⟩) (by rw [addr];exact al)
      (by rw [addr]
          have got : mappedBytes (mapping c.g q) (c.g.d.conn+2328) 8 = c.g.d.t.start := read
          rw [got];rfl)

theorem calc5 (h : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.entry 146))
    (x6 : s.regs.get? .x6 = some (c.g.d.t.handshakeMs * 1000))
    (x7 : s.regs.get? .x7 = some (c.g.d.t.start))
    : Route c s [ev c.g.d 146] (write c s 150 .x10 (c.g.d.t.handshake)) ∧
      Kept c (write c s 150 .x10 (c.g.d.t.handshake)) := by
  let q := phase c s 150
  have rd6 : (rX_bits (.Regidx 6)).run q = .ok (c.g.d.t.handshakeMs * 1000) q := by
    have p : q.regs.get? .x6 = some (c.g.d.t.handshakeMs * 1000) := (read_put_other _ _ _ _ (by decide)).trans x6
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ p]
  have rd7 : (rX_bits (.Regidx 7)).run q = .ok (c.g.d.t.start) q := by
    have p : q.regs.get? .x7 = some (c.g.d.t.start) := (read_put_other _ _ _ _ (by decide)).trans x7
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ p]
  refine quiet (j := 45) (op := .RTYPE (.Regidx 7,.Regidx 6,.Regidx 10,.ADD))
    (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
    (by simp [scratch,ScratchRegister]) pc h ?_
  exact add_effect _ _ (.Regidx 10) _ _ rd6 rd7 (by rw [BitVec.add_comm];rfl)


theorem calc6 (h : Kept c s) (pc : s.regs.get? .PC = some (atByte c.g.d.entry 150))
    (sp : s.regs.get? .x2 = some c.g.d.base)
    (word : s.regs.get? .x10 = some c.g.d.t.handshake) :
    Route c s [(c.g.d.entry+150,none,some (c.g.d.base+32,8))]
      (setReg (spill c (phase c s 152) 32 c.g.d.t.handshake) .PC (atByte c.g.d.entry 152)) := by
  let q := phase c s 152
  have qsp : q.regs.get? .x2 = some c.g.d.base := (read_put_other _ _ _ _ (by decide)).trans sp
  have rd : (rX_bits (.Regidx 10)).run q = .ok c.g.d.t.handshake q := by
    have got : q.regs.get? .x10 = some c.g.d.t.handshake :=
      (read_put_other _ _ _ _ (by decide)).trans word
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  have good := h.phaseAt 152
  have stk := stack c (i := 32) (by decide) (by decide)
  refine tick (i := 150) (t := spill c q 32 c.g.d.t.handshake) 46 (by decide) rfl (by decide) pc
    h.st 152 (by decide +kernel) _ ?_ (fun _ _ bad => by cases bad) ?_ ?_ ?_
  · unfold observe reg;rw [sp];rfl
  · intro a w eq;cases eq;exact stk.2
  · exact run_store_word (.Regidx 10) 32 (c.grants.stores _ good.st _ stk.1)
      stk.1.1 (.Regidx 2) (base := c.g.d.base)
      (by simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg];exact run_read _ _ _ qsp) rfl rd
  · unfold spill;rw [wordRegs];exact read_put _ _ _

theorem compute {prior : Address} (k : Flow c s (c.g.d.entry+126) prior) :
    ∃ t, Route c s ((block c.g.d.toArgs 7).take 7) t ∧ Flow c t (c.g.d.entry+152) prior ∧
      mappedBytes (mapping c.g t) (c.g.d.base+32) 8 = c.g.d.t.handshake := by
  let b1 := write c s 130 .x6 (c.g.d.t.handshakeMs)
  have p0x18 : s.regs.get? .x18 = some (c.g.d.node) := by
    simp (disch := decide) only [write,phase,setReg,read_put_other,read_put,k.node,k.conn]
  obtain ⟨r1,k1⟩ := calc0 k.mem k.pc p0x18
    (congrArg Timers.handshakeMs (timers k).symm)
  let b2 := write c b1 134 .x7 (1000)
  obtain ⟨r2,k2⟩ := calc1 k1 (read_put _ _ _)
  let b3 := write c b2 138 .x6 (c.g.d.t.handshakeMs * 1000)
  have p2x6 : b2.regs.get? .x6 = some (c.g.d.t.handshakeMs) := by
    simp (disch := decide) only [b2,b1,write,phase,setReg,read_put_other,read_put,k.node,k.conn]
  have p2x7 : b2.regs.get? .x7 = some (1000) := by
    simp (disch := decide) only [b2,b1,write,phase,setReg,read_put_other,read_put,k.node,k.conn]
  obtain ⟨r3,k3⟩ := calc2 k2 (read_put _ _ _) p2x6 p2x7
  let b4 := write c b3 142 .x31 (c.g.d.conn+2047)
  have p3x9 : b3.regs.get? .x9 = some (c.g.d.conn) := by
    simp (disch := decide) only [b3,b2,b1,write,phase,setReg,read_put_other,read_put,k.node,k.conn]
  obtain ⟨r4,k4⟩ := calc3 k3 (read_put _ _ _) p3x9
  let b5 := write c b4 146 .x7 (c.g.d.t.start)
  have p4x31 : b4.regs.get? .x31 = some (c.g.d.conn+2047) := by
    simp (disch := decide) only [b4,b3,b2,b1,write,phase,setReg,read_put_other,read_put,k.node,k.conn]
  obtain ⟨r5,k5⟩ := calc4 k4 (read_put _ _ _) p4x31
    (congrArg Timers.start (timers k).symm)
  let b6 := write c b5 150 .x10 (c.g.d.t.handshake)
  have p5x6 : b5.regs.get? .x6 = some (c.g.d.t.handshakeMs * 1000) := by
    simp (disch := decide) only [b5,b4,b3,b2,b1,write,phase,setReg,read_put_other,read_put,k.node,k.conn]
  have p5x7 : b5.regs.get? .x7 = some (c.g.d.t.start) := by
    simp (disch := decide) only [b5,b4,b3,b2,b1,write,phase,setReg,read_put_other,read_put,k.node,k.conn]
  obtain ⟨r6,k6⟩ := calc5 k5 (read_put _ _ _) p5x6 p5x7
  have sp : b6.regs.get? .x2 = some c.g.d.base := by
    simp (disch := decide) only [b6,b5,b4,b3,b2,b1,write,phase,setReg,read_put_other,k.sp]
  have word : b6.regs.get? .x10 = some c.g.d.t.handshake := by
    simp (disch := decide) only [b6,write,phase,setReg,read_put_other,read_put]
  have r7 := calc6 k6 (read_put _ _ _) sp word
  let q := phase c b6 152
  let t := setReg (spill c q 32 c.g.d.t.handshake) .PC (atByte c.g.d.entry 152)
  have kt : Kept c t :=
    (spillKept c (k6.phaseAt _) 32 _ (by decide) (by decide)).set .PC _ (by simp [scratch,ScratchRegister])
  have init : initialized c q := k.init
  have same (j) (hj : j+8 ≤ 32) :=
    peekOther c q c.g.d.t.handshake 32 j (by decide) (by omega) (by decide) (.inr hj)
  refine ⟨t,.append r1 (.append r2 (.append r3 (.append r4 (.append r5 (.append r6 r7))))),
    ⟨⟨kt,spillInit c init 32 c.g.d.t.handshake (by decide) (by decide),?_,?_,?_,?_,
      (same 8 (by decide)).trans k.saved9,(same 16 (by decide)).trans k.saved18,
      (same 24 (by decide)).trans k.saved19⟩,read_put _ _ _,?_,
      (wakeOther c q _ 32 (by decide) (by decide)).trans k.current⟩,
    peekSelf c q _ 32 (by decide) (by decide)⟩
  · simp (disch := decide) only [t,q,b6,b5,b4,b3,b2,b1,write,phase,spill,setReg,wordRegs,read_put_other,k.conn]
  · simp (disch := decide) only [t,q,b6,b5,b4,b3,b2,b1,write,phase,spill,setReg,wordRegs,read_put_other,k.node]
  · simp (disch := decide) only [t,q,b6,b5,b4,b3,b2,b1,write,phase,spill,setReg,wordRegs,read_put_other,k.wake]
  · have eq := same 0 (by decide)
    simp [peek,atByte] at eq
    exact eq.trans k.saved1
  · simp (disch := decide) only [t,q,spill,phase,setReg,wordRegs,read_put_other,sp]

end Quic.ConnDeadline.RVBody
