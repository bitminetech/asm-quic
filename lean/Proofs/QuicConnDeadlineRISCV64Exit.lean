import Proofs.QuicConnDeadlineRISCV64Merge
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


open Quic.CloseTimer.RISCV64 (add_immediate wordRegs)
open Sail.ConcurrencyInterfaceV1.PreSail
set_option linter.unusedSimpArgs false
variable (c : Call)

theorem linkAligned : Sail.BitVec.access c.g.d.ret 0 = 0#1 := by
  rw [c.g.d.resumePC,c.g.d.l.callIdentity,c.g.d.call,c.g.d.l.elfFixed (Or.inr (Or.inr rfl))]
  decide +kernel

theorem reload1 (h : Kept c s)
    (pc : s.regs.get? .PC = some (atByte c.g.d.entry 160))
    (sp : s.regs.get? .x2 = some c.g.d.base)
    (got : mappedBytes (mapping c.g s) c.g.d.base 8 = c.g.d.ret) :
    Route c s [(c.g.d.entry+160,some (c.g.d.base,8),none)] (write c s 162 .x1 c.g.d.ret) ∧
      Kept c (write c s 162 .x1 c.g.d.ret) := by
  let q := phase c s 162
  have good := h.phaseAt 162
  have rd : (rX_bits (.Regidx 2)).run q = .ok c.g.d.base q := by
    have ptr : q.regs.get? .x2 = some c.g.d.base := (read_put_other _ _ _ _ (by decide)).trans sp
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ ptr]
  have fit : c.g.d.readable c.g.d.base 8 := by
    right;right
    have z := (portion c.grants.loans.stackOk (i := 0) (n := 8) (by change 0+8 ≤ 48;decide)).2
    change inside c.g.d.stack (c.g.d.base+0#64) 8 at z
    rw [BitVec.add_zero] at z
    exact z
  refine ⟨tick (i := 160) (t := setReg q .x1 c.g.d.ret) 50 (by decide) rfl
    (by decide) pc h.st 162 (by decide +kernel) _ ?_ ?_ (fun _ _ bad => by cases bad)
    ?_ ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)),
    (good.set .x1 _ (by simp [scratch])).set .PC _ (by simp [scratch,ScratchRegister])⟩
  · unfold observe reg;rw [sp];rfl
  · intro a n eq;cases eq;exact fit
  · have al : c.g.d.base.toNat % 8 = 0 := by
      simpa [atByte] using (stack c (i := 0) (by decide) (by decide)).1.1
    have addr : c.g.d.base + sign_extend (m := 64) (0 : BitVec 12) = c.g.d.base := by exact BitVec.add_zero _
    exact loadWord c good.st 0 _ (.Regidx 1) _ rd (by rw [addr];exact ⟨rfl,al,.inl fit⟩)
      (by rw [addr];exact al) (by
        rw [addr]
        have e : mappedBytes (mapping c.g q) c.g.d.base 8 = c.g.d.ret := got
        rw [e];rfl)

theorem reload9 (h : Kept c s)
    (pc : s.regs.get? .PC = some (atByte c.g.d.entry 162))
    (sp : s.regs.get? .x2 = some c.g.d.base)
    (got : mappedBytes (mapping c.g s) (c.g.d.base+8) 8 = (reg c.g.s .x9)) :
    Route c s [(c.g.d.entry+162,some ((c.g.d.base+8),8),none)] (write c s 164 .x9 (reg c.g.s .x9)) ∧
      Kept c (write c s 164 .x9 (reg c.g.s .x9)) := by
  let q := phase c s 164
  have good := h.phaseAt 164
  have rd : (rX_bits (.Regidx 2)).run q = .ok c.g.d.base q := by
    have ptr : q.regs.get? .x2 = some c.g.d.base := (read_put_other _ _ _ _ (by decide)).trans sp
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ ptr]
  have fit : c.g.d.readable (c.g.d.base+8) 8 := by
    right;right
    exact (portion c.grants.loans.stackOk (i := 8) (n := 8) (by change 8+8 ≤ 48;decide)).2
  refine ⟨tick (i := 162) (t := setReg q .x9 (reg c.g.s .x9)) 51 (by decide) rfl
    (by decide) pc h.st 164 (by decide +kernel) _ ?_ ?_ (fun _ _ bad => by cases bad)
    ?_ ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)),
    (good.set .x9 _ (by simp [scratch])).set .PC _ (by simp [scratch,ScratchRegister])⟩
  · unfold observe reg;rw [sp];rfl
  · intro a n eq;cases eq;exact fit
  · have al : (c.g.d.base+8).toNat % 8 = 0 := by
      exact (stack c (i := 8) (by decide) (by decide)).1.1
    have addr : c.g.d.base + sign_extend (m := 64) (8 : BitVec 12) = (c.g.d.base+8) := rfl
    exact loadWord c good.st 8 _ (.Regidx 9) _ rd (by rw [addr];exact ⟨rfl,al,.inl fit⟩)
      (by rw [addr];exact al) (by
        rw [addr]
        have e : mappedBytes (mapping c.g q) (c.g.d.base+8) 8 = (reg c.g.s .x9) := got
        rw [e];rfl)

theorem reload18 (h : Kept c s)
    (pc : s.regs.get? .PC = some (atByte c.g.d.entry 164))
    (sp : s.regs.get? .x2 = some c.g.d.base)
    (got : mappedBytes (mapping c.g s) (c.g.d.base+16) 8 = (reg c.g.s .x18)) :
    Route c s [(c.g.d.entry+164,some ((c.g.d.base+16),8),none)] (write c s 166 .x18 (reg c.g.s .x18)) ∧
      Kept c (write c s 166 .x18 (reg c.g.s .x18)) := by
  let q := phase c s 166
  have good := h.phaseAt 166
  have rd : (rX_bits (.Regidx 2)).run q = .ok c.g.d.base q := by
    have ptr : q.regs.get? .x2 = some c.g.d.base := (read_put_other _ _ _ _ (by decide)).trans sp
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ ptr]
  have fit : c.g.d.readable (c.g.d.base+16) 8 := by
    right;right
    exact (portion c.grants.loans.stackOk (i := 16) (n := 8) (by change 16+8 ≤ 48;decide)).2
  refine ⟨tick (i := 164) (t := setReg q .x18 (reg c.g.s .x18)) 52 (by decide) rfl
    (by decide) pc h.st 166 (by decide +kernel) _ ?_ ?_ (fun _ _ bad => by cases bad)
    ?_ ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)),
    (good.set .x18 _ (by simp [scratch])).set .PC _ (by simp [scratch,ScratchRegister])⟩
  · unfold observe reg;rw [sp];rfl
  · intro a n eq;cases eq;exact fit
  · have al : (c.g.d.base+16).toNat % 8 = 0 := by
      exact (stack c (i := 16) (by decide) (by decide)).1.1
    have addr : c.g.d.base + sign_extend (m := 64) (16 : BitVec 12) = (c.g.d.base+16) := rfl
    exact loadWord c good.st 16 _ (.Regidx 18) _ rd (by rw [addr];exact ⟨rfl,al,.inl fit⟩)
      (by rw [addr];exact al) (by
        rw [addr]
        have e : mappedBytes (mapping c.g q) (c.g.d.base+16) 8 = (reg c.g.s .x18) := got
        rw [e];rfl)

theorem reload19 (h : Kept c s)
    (pc : s.regs.get? .PC = some (atByte c.g.d.entry 166))
    (sp : s.regs.get? .x2 = some c.g.d.base)
    (got : mappedBytes (mapping c.g s) (c.g.d.base+24) 8 = (reg c.g.s .x19)) :
    Route c s [(c.g.d.entry+166,some ((c.g.d.base+24),8),none)] (write c s 168 .x19 (reg c.g.s .x19)) ∧
      Kept c (write c s 168 .x19 (reg c.g.s .x19)) := by
  let q := phase c s 168
  have good := h.phaseAt 168
  have rd : (rX_bits (.Regidx 2)).run q = .ok c.g.d.base q := by
    have ptr : q.regs.get? .x2 = some c.g.d.base := (read_put_other _ _ _ _ (by decide)).trans sp
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ ptr]
  have fit : c.g.d.readable (c.g.d.base+24) 8 := by
    right;right
    exact (portion c.grants.loans.stackOk (i := 24) (n := 8) (by change 24+8 ≤ 48;decide)).2
  refine ⟨tick (i := 166) (t := setReg q .x19 (reg c.g.s .x19)) 53 (by decide) rfl
    (by decide) pc h.st 168 (by decide +kernel) _ ?_ ?_ (fun _ _ bad => by cases bad)
    ?_ ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)),
    (good.set .x19 _ (by simp [scratch])).set .PC _ (by simp [scratch,ScratchRegister])⟩
  · unfold observe reg;rw [sp];rfl
  · intro a n eq;cases eq;exact fit
  · have al : (c.g.d.base+24).toNat % 8 = 0 := by
      exact (stack c (i := 24) (by decide) (by decide)).1.1
    have addr : c.g.d.base + sign_extend (m := 64) (24 : BitVec 12) = (c.g.d.base+24) := rfl
    exact loadWord c good.st 24 _ (.Regidx 19) _ rd (by rw [addr];exact ⟨rfl,al,.inl fit⟩)
      (by rw [addr];exact al) (by
        rw [addr]
        have e : mappedBytes (mapping c.g q) (c.g.d.base+24) 8 = (reg c.g.s .x19) := got
        rw [e];rfl)

theorem exitRun {value : Address} (k : Back c s (c.g.d.entry+160) value) :
    ∃ t, Route c s (block c.g.d.toArgs 11) t ∧ ABI c t ∧ Frame c t ∧
      t.regs.get? .x10 = some 0 ∧ mappedBytes (mapping c.g t) c.g.d.wake 8 = value := by
  let b1 := write c s 162 .x1 c.g.d.ret
  obtain ⟨r1,k1⟩ := reload1 c k.mem k.pc k.sp k.saved1
  have sp1 : b1.regs.get? .x2 = some c.g.d.base := by
    simp (disch := decide) only [b1,write,phase,setReg,read_put_other,k.sp]
  let b2 := write c b1 164 .x9 (reg c.g.s .x9)
  obtain ⟨r2,k2⟩ := reload9 c k1 (read_put _ _ _) sp1 k.saved9
  have sp2 : b2.regs.get? .x2 = some c.g.d.base := by
    simp (disch := decide) only [b2,write,phase,setReg,read_put_other,sp1]
  let b3 := write c b2 166 .x18 (reg c.g.s .x18)
  obtain ⟨r3,k3⟩ := reload18 c k2 (read_put _ _ _) sp2 k.saved18
  have sp3 : b3.regs.get? .x2 = some c.g.d.base := by
    simp (disch := decide) only [b3,write,phase,setReg,read_put_other,sp2]
  let b4 := write c b3 168 .x19 (reg c.g.s .x19)
  obtain ⟨r4,k4⟩ := reload19 c k3 (read_put _ _ _) sp3 k.saved19
  have sp4 : b4.regs.get? .x2 = some c.g.d.base := by
    simp (disch := decide) only [b4,write,phase,setReg,read_put_other,sp3]
  let b5 := write c b4 170 .x2 (c.g.d.base+48)
  have rd : (rX_bits (.Regidx 2)).run (phase c b4 170) = .ok c.g.d.base (phase c b4 170) := by
    have got : (phase c b4 170).regs.get? .x2 = some c.g.d.base :=
      (read_put_other _ _ _ _ (by decide)).trans sp4
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  have move : Route c b4 [ev c.g.d 168] b5 ∧ Kept c b5 :=
    quiet (j := 54) (r := .x2) (op := .C_ADDI16SP 3)
      (by decide) rfl (by decide) (by decide +kernel) rfl (by intros;rfl)
      (by simp [scratch]) (read_put _ _ _) k4 (add_immediate 48 (.Regidx 2) (.Regidx 2) _ rd rfl)
  let q := phase c b5 172
  let t := setReg (setReg q .nextPC c.g.d.ret) .PC c.g.d.ret
  have good := move.2.phaseAt 172
  have link : q.regs.get? .x1 = some c.g.d.ret := by
    simp (disch := decide) only [q,b5,b4,b3,b2,b1,write,phase,setReg,read_put_other,read_put]
  have last : Route c b5 [ev c.g.d 170] t := by
    refine tick (i := 170) (t := setReg q .nextPC c.g.d.ret) 55
      (by decide) rfl (by decide) (read_put _ _ _) move.2.st
      172 (by decide +kernel) _ rfl
      (by intro a n bad;cases bad) (by intro a n bad;cases bad)
      ?_ (read_put _ _ _)
    obtain ⟨_,_,_,_,_,_,zca,lpad⟩ := c.grants.controls q good.st
    exact run_link_return q _ (atByte c.g.d.entry 172) link (read_put _ _ _)
      (linkAligned c) zca lpad
  refine ⟨t,.cons r1 (.cons r2 (.cons r3 (.cons r4 (.cons move.1 last)))),
    ⟨read_put _ _ _,?_⟩,k.mem.outside,?_,k.current⟩
  · intro r no
    by_cases e1 : r = .x1
    · subst r
      simp (disch := decide) only [t,q,b5,b4,b3,b2,b1,write,phase,setReg,read_put_other,read_put,c.grants.link]
    by_cases e9 : r = .x9
    · subst r
      obtain ⟨v,hv⟩ := c.grants.saved .x9 (by simp)
      simp (disch := decide) only [t,q,b5,b4,b3,b2,b1,write,phase,setReg,read_put_other,read_put,reg,hv,Option.getD_some]
    by_cases e18 : r = .x18
    · subst r
      obtain ⟨v,hv⟩ := c.grants.saved .x18 (by simp)
      simp (disch := decide) only [t,q,b5,b4,b3,b2,b1,write,phase,setReg,read_put_other,read_put,reg,hv,Option.getD_some]
    by_cases e19 : r = .x19
    · subst r
      obtain ⟨v,hv⟩ := c.grants.saved .x19 (by simp)
      simp (disch := decide) only [t,q,b5,b4,b3,b2,b1,write,phase,setReg,read_put_other,read_put,reg,hv,Option.getD_some]
    by_cases sp : r = .x2
    · subst r
      simp (disch := decide) only [t,q,b5,write,phase,setReg,read_put_other,read_put,c.grants.sp]
    exact ((good.set .nextPC c.g.d.ret (by simp [scratch,ScratchRegister])).set .PC c.g.d.ret
      (by simp [scratch,ScratchRegister])).regs r no e1 sp e9 e18 e19
  · simp (disch := decide) only [t,q,b5,b4,b3,b2,b1,write,phase,setReg,read_put_other,k.zero]

end Quic.ConnDeadline.RVBody
