import Proofs.QuicCheckEventRISCV64Bits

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

open Quic.CloseTimer.RISCV64 (add_immediate run_store_word wordRegs)
open Quic.HeapFree.RISCV64 (reg)
variable (c)

def base (c : Call) := c.g.d.a.sp-16
def start := write c c.g.s 2 .x2 (base c)
def saved := setReg (patchWord (phase c (start c) 4) (c.g.physical (base c+8))
  c.g.d.a.ret) .PC (atByte c.g.d.a.entry 4)

theorem initial : Kept c c.g.s :=
  ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ _ _ => rfl,.refl _⟩

theorem align : (base c+8).toNat % 8 = 0 := by
  have m : c.g.d.a.sp.toNat % 16 = 0 := c.g.d.aligned.2.2.2
  have n := c.g.d.stack.1
  unfold base
  rw [BitVec.toNat_add,frameBase c.g.d,show (8 : Address).toNat = 8 by rfl]
  omega

theorem startRun : Route c c.g.s [ev c.g.d.a 0] (start c) ∧ Kept c (start c) := by
  let q := phase c c.g.s 2
  have rd : (rX_bits (.Regidx 2)).run q = .ok c.g.d.a.sp q := by
    have got : q.regs.get? .x2 = some c.g.d.a.sp := (read_put_other _ _ _ _ (by decide)).trans c.grants.sp
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  refine quiet (c := c) (s := c.g.s) (i := 0) (j := 0) (fall := 2) (r := .x2)
    (op := .C_ADDI (-16,.Regidx 2)) (by decide) rfl
    (by decide) (by decide +kernel) rfl
    (by intros;rfl) (by simp [scratch]) (by simp [atByte,c.grants.pc]) (initial c) ?_
  exact add_immediate (-16) (.Regidx 2) (.Regidx 2) _ rd (by
    have eq : c.g.d.a.sp + (-16 : BitVec 12).signExtend 64 = base c := by
      change c.g.d.a.sp + (-16#64) = _;unfold base;bv_omega
    rw [eq];rfl)

theorem linkWritable : canWrite c.g (base c+8) :=
  .inr ⟨8,by decide,by decide,rfl⟩

theorem enter (c : Call) :
    ∃ s, Route c c.g.s (blocks c.g.d.a).start s ∧ At c (.test .room) s := by
  obtain ⟨first,h⟩ := startRun c
  let q := phase c (start c) 4
  have sp : (start c).regs.get? .x2 = some (base c) :=
    (read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _)
  have qsp : q.regs.get? .x2 = some (base c) := (read_put_other _ _ _ _ (by decide)).trans sp
  have rd : (rX_bits (.Regidx 1)).run q = .ok c.g.d.a.ret q := by
    have got : q.regs.get? .x1 = some c.g.d.a.ret := by
      simp (disch := decide) only [q,phase,start,write,setReg,read_put_other,c.grants.link]
    simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg,run_read _ _ _ got]
  have good := h.phaseAt 4
  have last : Route c (start c) [save c.g.d.a 2 (c.g.d.a.sp-8) 8] (saved c) := by
    refine tick (i := 2) (t := patchWord q (c.g.physical (base c+8)) c.g.d.a.ret) 1
      (by decide) rfl (by decide) (read_put _ _ _) h.st 4 (by decide +kernel) _ ?_ ?_ ?_ ?_ ?_
    · unfold observe save reg;erw [sp]
      simp [base];congr 3 <;> bv_omega
    · intro a n bad;cases bad
    · intro a n eq
      change some (c.g.d.a.sp-8,8) = some (a,n) at eq
      cases eq
      rw [show c.g.d.a.sp-8 = base c+8 by unfold base;bv_omega];exact linkWritable c
    · exact run_store_word (.Regidx 1) 8 (c.grants.stores _ good.st _ (linkWritable c))
        (align c) (.Regidx 2) (base := base c)
        (by simp [rX_bits,rX,Sail.BitVec.toNatInt,regval_from_reg];exact run_read _ _ _ qsp) rfl rd
    · rw [wordRegs];exact read_put _ _ _
  have inside : ∀ j < 8, writable c.g.d.a (atByte (base c+8) j) := by
    intro j hj
    right
    change c.g.d.a.frame.Contains (atByte (atByte (base c) 8) j)
    unfold atByte
    rw [BitVec.add_assoc,← BitVec.ofNat_add]
    exact member (r := c.g.d.a.frame) (frameValid c.g.d) (i := 8+j) (by change 8+j < 16;omega)
  have f : Kept c (saved c) :=
    (good.patch _ _ (linkWritable c) inside).set .PC _ (by simp [scratch])
  refine ⟨saved c,first.append last,⟨f,?_,?_,?_,?_,?_⟩,read_put _ _ _,True.intro⟩
  · simp (disch := decide) only [saved,phase,setReg,wordRegs,read_put_other,sp,base]
  · rw [show c.g.d.a.sp-8 = base c+8 by unfold base;bv_omega]
    exact mappedWrite c q _ _ (linkWritable c)
  all_goals simp (disch := decide) only [saved,phase,start,write,setReg,wordRegs,read_put_other,
    c.grants.event,c.grants.room,c.grants.output]

end Quic.CheckEvent.RVBody
