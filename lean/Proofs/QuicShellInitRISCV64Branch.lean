import Proofs.QuicShellInitRISCV64Body
import Proofs.QuicShellInitRISCV64Decode
import Proofs.RISCV64WordRAM
import Proofs.QuicShellAddressRISCV64Effects

noncomputable section
namespace Quic.ShellInit.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellSockaddr (Address TraceEvent Within Apart)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000





variable {c : Context} {n : Nat} {s : RAMMachine}

private theorem branchLT (s : RAMMachine) (pc : Address) (imm : BitVec 13) (lhsReg rhsReg : regidx)
    (lhs rhs : Address) (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits lhsReg).run s = .ok lhs s)
    (right : (rX_bits rhsReg).run s = .ok rhs s)
    (aligned : Sail.BitVec.access (pc + sign_extend (m := 64) imm) 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE imm rhsReg lhsReg .BLTU).run s =
      .ok (.Retire_Success ()) (if lhs.toNat < rhs.toNat then put s .nextPC (pc + sign_extend (m := 64) imm) else s) := by
  have jump := permit_jump s _ aligned compressed
  simp only [execute_BTYPE, run_bind, left, right, run_pure, run_read s .PC pc atPC, jump]
  by_cases h : lhs.toNat < rhs.toNat <;>
    simp [zopz0zI_u, Sail.BitVec.toNatInt, h, run_pure, run_bind, run_read s .PC pc atPC, jump, RETIRE_SUCCESS]


def clearTrace (c : Context) : List TraceEvent :=
  [(atSite c.base 44,none,some (c.ctx + 8,8)),(atSite c.base 48,none,none)]

theorem clear (e : Entry c n) (f : Ready c n s 13 44 false)
    (ctx : s.regs.get? .x11 = some c.ctx) (ok : required ≤ n) :
    ∃ t, Fetched c.base s (clearTrace c) t ∧ Ready c n t 13 50 true ∧
      t.regs.get? .x10 = some 0 := by
  let u := stage c s 44 4
  let v := patchWord u c.physicalCount 0
  have fu := f.toStateOK.nextPC 44 4
  have fv : StateOK c n v 13 true := StateOK.clear e fu ok
  have ptr : u.regs.get? .x11 = some c.ctx :=
    (read_put_other _ .nextPC .x11 _ (by decide)).trans ctx
  have d44 : DecodedAt c s 44 4 (.STORE (8,r 0,r 11,8)) := by
    refine .full _ (by decide) ?_
    rw [wordAt _ _ _ (by decide)]
    exact decode44 _ (noLanding e f.stable)
  have effect : (executeSite (.STORE (8,r 0,r 11,8))).run u = .ok (.Retire_Success ()) v :=
    run_store_word (word := 0) (r 0) 8 (e.writeCount ok u fu.stable)
      (alignedOffset _ 8 e.geometry.aligned.1 (by decide)) _ (read11 _ _ ptr) rfl rfl
  have obs : observeAt c.base s = some (atSite c.base 44,none,some (c.ctx+8,8)) := by
    simp only [observeAt,f.pc,Bind.bind,Option.bind,offsetAt _ 44 (by decide)]
    rw [if_neg (by decide),if_neg (by decide),if_neg (by decide),if_true,ctx]; rfl
  have npc : v.regs.get? .nextPC = some (atSite c.base 48) := by
    unfold v; rw [wordRegs]; exact read_put _ _ _
  let a := put v .PC (atSite c.base 48)
  have fa : StateOK c n a 13 true := fv.putReg .PC _ (by decide)
  have pc : a.regs.get? .PC = some (atSite c.base 48) := read_put _ _ _
  have d48 : DecodedAt c a 48 2 (.C_LI (0,r 10)) :=
    .compressed _ (by decide) (decode48 _ (zca e fa.stable))
  have obs' : observeAt c.base a = some (atSite c.base 48,none,none) := by
    simp only [observeAt,pc,Bind.bind,Option.bind,offsetAt _ 48 (by decide)]
    rfl
  let b := stage c a 48 2
  let d := put b .x10 (0#64)
  have fd : StateOK c n d 13 true := (fa.nextPC _ _).putReg .x10 _ (by decide)
  have eff : (executeSite (.C_LI (0,r 10))).run b = .ok (.Retire_Success ()) d :=
    add_immediate 0 (r 0) (r 10) 0 rfl (write10 _ _)
  have npc' : d.regs.get? .nextPC = some (atSite c.base 50) :=
    (read_put_other _ .x10 .nextPC _ (by decide)).trans (read_put _ _ _)
  refine ⟨_,.next obs (retireAt e f.stable f.pc (by decide) d44 effect npc)
    (.next obs' (retireAt e fa.stable pc (by decide) d48 eff npc') (.done _)),
    ⟨fd.putReg .PC _ (by decide),read_put _ _ _,?_⟩,?_⟩
  · simp (disch := decide) only [d,b,a,v,u,stage,read_put_other,wordRegs,f.sp]
  · exact (read_put_other _ .PC .x10 _ (by decide)).trans (read_put _ _ _)

def branchTrace (c : Context) (short : Bool) : List TraceEvent :=
  (atSite c.base 40,none,none) :: (if short then [] else clearTrace c)

theorem branch (e : Entry c n) (f : Ready c n s 13 40 false)
    (size : s.regs.get? .x5 = some (mappedBytes c.mapping c.ctx 8))
    (limit : s.regs.get? .x6 = some (176#64))
    (ctx : s.regs.get? .x11 = some c.ctx) (rc : s.regs.get? .x10 = some (1#64)) :
    ∃ t, Fetched c.base s (branchTrace c (decide (n < required))) t ∧
      Ready c n t 13 50 true ∧ t.regs.get? .x10 = some (result n) := by
  let u := stage c s 40 4
  have fu := f.toStateOK.nextPC 40 4
  have d40 : DecodedAt c s 40 4 (.BTYPE (10,r 6,r 5,.BLTU)) := by
    refine .full _ (by decide) ?_
    rw [wordAt _ _ _ (by decide)]
    exact decode40 _ (noLanding e f.stable)
  have obs : observeAt c.base s = some (atSite c.base 40,none,none) := by
    simp only [observeAt,f.pc,Bind.bind,Option.bind,offsetAt _ 40 (by decide)]; rfl
  have pc : u.regs.get? .PC = some (atSite c.base 40) :=
    (read_put_other _ .nextPC .PC _ (by decide)).trans f.pc
  have target : atSite c.base 40 + sign_extend (m := 64) (10#13) = atSite c.base 50 :=
    atSite_advance _ 40 10
  have effect := branchLT u _ (10#13) _ _ _ _ pc
    (read5 _ _ ((read_put_other _ .nextPC .x5 _ (by decide)).trans size))
    (read6 _ _ ((read_put_other _ .nextPC .x6 _ (by decide)).trans limit))
    (by rw [target]; exact e.alignedCode 50 (by decide)) (zca e fu.stable)
  rw [target,e.size,show (176#64).toNat = required by decide] at effect
  by_cases short : n < required
  · rw [if_pos short] at effect
    simp only [branchTrace,short,decide_true,if_true,result]
    let v := put u .nextPC (atSite c.base 50)
    have fv : StateOK c n v 13 false := fu.putReg .nextPC _ (by decide)
    have complete : StateOK c n v 13 true :=
      ⟨fv.stable,fv.saved,fv.frame,fun _ ok => False.elim (Nat.not_le.mpr short ok)⟩
    refine ⟨_,.next obs (retireAt e f.stable f.pc (by decide) d40 effect (read_put _ _ _))
      (.done _),⟨complete.putReg .PC _ (by decide),read_put _ _ _,?_⟩,?_⟩
    · simp (disch := decide) only [u,stage,read_put_other,f.sp]
    · simp (disch := decide) only [u,stage,read_put_other,rc]; rfl
  · rw [if_neg short] at effect
    simp only [branchTrace,short,decide_false,Bool.false_eq_true,if_false,result]
    have ready : Ready c n (put u .PC (atSite c.base 44)) 13 44 false := by
      refine ⟨fu.putReg _ _ (by decide),read_put _ _ _,?_⟩
      simp (disch := decide) only [u,stage,read_put_other,f.sp]
    obtain ⟨t,run,done,hx⟩ := clear e ready
      (by simp (disch := decide) only [u,stage,read_put_other,ctx]) (Nat.le_of_not_lt short)
    exact ⟨t,.next obs (retireAt e f.stable f.pc (by decide) d40 effect (read_put _ _ _)) run,done,hx⟩


end Quic.ShellInit.RISCV64
