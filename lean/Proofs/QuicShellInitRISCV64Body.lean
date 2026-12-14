import Proofs.QuicShellInitRISCV64Restore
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

private def regStep (c : Context) (s : RAMMachine) (off width : Nat)
    (reg : Register) (value : RegisterType reg) : RAMMachine :=
  put (put (stage c s off width) reg value) .PC (atSite c.base (off + width))

private theorem regTrace {off width : Nat} {instr : instruction}
    {reg : Register} {value : RegisterType reg} {ev : TraceEvent} {done : Bool}
    (e : Entry c n) (f : Ready c n s 13 off done) (site : off ∈ offsets)
    (dec : DecodedAt c s off width instr) (scratch : reg ∈ mutableRegs)
    (nonPC : .nextPC ≠ reg) (nonSP : .x2 ≠ reg)
    (effect : (executeSite instr).run (stage c s off width) =
      .ok (.Retire_Success ()) (put (stage c s off width) reg value))
    (observation : observeAt c.base s = some ev) :
    Fetched c.base s [ev] (regStep c s off width reg value) ∧
    Ready c n (regStep c s off width reg value) 13 (off + width) done := by
  have next := (read_put_other (stage c s off width) reg .nextPC value nonPC).trans
    (read_put s .nextPC (atSite c.base (off + width)))
  have retired := retireAt e f.stable f.pc site dec effect next
  have fv := (f.toStateOK.nextPC off width).putReg reg value scratch
  refine ⟨.next observation retired (.done _),fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩
  exact (read_put_other _ .PC .x2 _ (by decide)).trans ((read_put_other _ _ _ _ nonSP).trans
    ((read_put_other _ .nextPC .x2 _ (by decide)).trans f.sp))

private theorem moveCtx (s : RAMMachine) (x : Address) (h : s.regs.get? .x10 = some x) :
    (executeSite (.C_MV (r 11,r 10))).run s = .ok (.Retire_Success ()) (put s .x11 x) := by
  change (execute_RTYPE (r 10) (r 0) (r 11) .ADD).run s = _
  have zero : (rX_bits (r 0)).run s = .ok (0#64) s := rfl
  simp only [execute_RTYPE, run_bind, zero, read10 s _ h, BitVec.zero_add, write11, run_pure]
  rfl

def setupTrace (c : Context) : List TraceEvent :=
  [(atSite c.base 28,some (c.ctx,8),none),(atSite c.base 32,none,none),
   (atSite c.base 36,none,none),(atSite c.base 38,none,none)]

theorem setup (e : Entry c n) (f : Ready c n s 13 28 false) (ctx : s.regs.get? .x10 = some c.ctx) :
    ∃ t, Fetched c.base s (setupTrace c) t ∧ Ready c n t 13 40 false ∧
      t.regs.get? .x5 = some (mappedBytes c.mapping c.ctx 8) ∧
      t.regs.get? .x6 = some (176#64) ∧ t.regs.get? .x11 = some c.ctx ∧
      t.regs.get? .x10 = some (1#64) := by
  let u := stage c s 28 4
  let size := mappedBytes c.mapping c.ctx 8
  have ptr : u.regs.get? .x10 = some c.ctx :=
    (read_put_other _ .nextPC .x10 _ (by decide)).trans ctx
  have fu := f.toStateOK.nextPC 28 4
  have eff : (executeSite (.LOAD (0,r 10,r 5,false,8))).run u =
      .ok (.Retire_Success ()) (put u .x5 size) := by
    refine executeLoad _ _ _ _ _ _ ?_ (write5 _ _)
    change (vmem_read (r 10) (0#64) 8 (.Load .Data) false false false).run u = _
    refine grantRead e fu.stable _ (read10 _ _ ptr) ?_ ?_
    · rw [BitVec.add_zero]; exact e.header u fu.stable
    · rw [BitVec.add_zero]; exact e.geometry.aligned.1
  have d28 : DecodedAt c s 28 4 (.LOAD (0,r 10,r 5,false,8)) := by
    refine .full _ (by decide) ?_
    rw [wordAt _ _ _ (by decide)]
    exact decode28 _ (noLanding e f.stable)
  have obs28 : observeAt c.base s = some (atSite c.base 28,some (c.ctx,8),none) := by
    simp only [observeAt,f.pc,Bind.bind,Option.bind,offsetAt _ 28 (by decide)]
    rw [if_neg (by decide),if_neg (by decide),if_true,ctx]; rfl
  obtain ⟨t28,f32⟩ := regTrace e f (by decide) d28 (by decide) (by decide) (by decide) eff obs28
  let s32 := regStep c s 28 4 .x5 size
  have d32 : DecodedAt c s32 32 4 (.ITYPE (176,r 0,r 6,.ADDI)) := by
    refine .full _ (by decide) ?_
    rw [wordAt _ _ _ (by decide)]
    exact decode32 _ (noLanding e f32.stable)
  have obs32 : observeAt c.base s32 = some (atSite c.base 32,none,none) := by
    have here : s32.regs.get? .PC = some (atSite c.base 32) := f32.pc
    simp only [observeAt,here,Bind.bind,Option.bind,offsetAt _ 32 (by decide)]; rfl
  obtain ⟨t32,f36⟩ := regTrace (reg := .x6) (value := 176#64) e f32 (by decide) d32
    (by decide) (by decide) (by decide) (add_immediate 176 (r 0) (r 6) 0 rfl (write6 _ _)) obs32
  let s36 := regStep c s32 32 4 .x6 (176#64)
  have ctx36 : (stage c s36 36 2).regs.get? .x10 = some c.ctx := by
    simp (disch := decide) only [s36,s32,regStep,stage,read_put_other,ctx]
  have d36 : DecodedAt c s36 36 2 (.C_MV (r 11,r 10)) :=
    .compressed _ (by decide) (decode36 _ (zca e f36.stable))
  have obs36 : observeAt c.base s36 = some (atSite c.base 36,none,none) := by
    have here : s36.regs.get? .PC = some (atSite c.base 36) := f36.pc
    simp only [observeAt,here,Bind.bind,Option.bind,offsetAt _ 36 (by decide)]; rfl
  obtain ⟨t36,f38⟩ := regTrace e f36 (by decide) d36 (by decide) (by decide) (by decide)
    (moveCtx _ _ ctx36) obs36
  let s38 := regStep c s36 36 2 .x11 c.ctx
  have d38 : DecodedAt c s38 38 2 (.C_LI (1,r 10)) :=
    .compressed _ (by decide) (decode38 _ (zca e f38.stable))
  have obs38 : observeAt c.base s38 = some (atSite c.base 38,none,none) := by
    have here : s38.regs.get? .PC = some (atSite c.base 38) := f38.pc
    simp only [observeAt,here,Bind.bind,Option.bind,offsetAt _ 38 (by decide)]; rfl
  obtain ⟨t38,f40⟩ := regTrace (reg := .x10) (value := 1#64) e f38 (by decide) d38
    (by decide) (by decide) (by decide) (add_immediate 1 (r 0) (r 10) 0 rfl (write10 _ _)) obs38
  refine ⟨_,t28.append (t32.append (t36.append t38)),f40,?_,?_,?_,?_⟩ <;>
    simp (disch := decide) only [regStep,stage,read_put_other,read_put,size]


end Quic.ShellInit.RISCV64
