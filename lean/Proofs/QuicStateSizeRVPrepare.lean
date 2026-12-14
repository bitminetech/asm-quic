import Proofs.QuicStateSizeRVRestore
import Proofs.QuicStateSizeRVDecode
import Proofs.RISCV64WordRAM
import Proofs.QuicShellAddressRISCV64Effects

noncomputable section
namespace Quic.StateSize.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellSockaddr (Address TraceEvent Within Apart)
open Quic.Put24.Contract (Load)
open Quic.ShellInit.RISCV64 (executeSite Holds ReadGrant)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 20000
set_option maxHeartbeats 2100000





variable {c : Context} {n : Load .linuxRV} {s : RAMMachine}

def regStep (c : Context) (s : RAMMachine) (off width : Nat)
    (reg : Register) (value : RegisterType reg) : RAMMachine :=
  put (put (stage c s off width) reg value) .PC (atSite c.base (off + width))

theorem regTrace {off width : Nat} {instr : instruction}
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

private theorem moveCtx (s : RAMMachine) (x : Address) (h : s.regs.get? .x11 = some x) :
    (executeSite (.C_MV (r 9,r 11))).run s = .ok (.Retire_Success ()) (put s .x9 x) := by
  change (execute_RTYPE (r 11) (r 0) (r 9) .ADD).run s = _
  have zero : (rX_bits (r 0)).run s = .ok (0#64) s := rfl
  simp only [execute_RTYPE, run_bind, zero, read11 s _ h, BitVec.zero_add, write9, run_pure]
  rfl


abbrev cr : BitVec 3 → cregidx := .Cregidx

def startTrace (c : Context) : List TraceEvent :=
  [(atSite c.base 28,none,none),(atSite c.base 30,none,none),
   (atSite c.base 32,none,none),(atSite c.base 36,none,none)]

theorem prepare (e : Entry c n) (f0 : Ready c n s 13 28 false)
    (src : s.regs.get? .x10 = some c.ctx) (dst : s.regs.get? .x11 = some c.dest) :
    ∃ t, Fetched c.base s (startTrace c) t ∧ Ready c n t 13 40 false ∧
      t.regs.get? .x9 = some c.dest ∧ t.regs.get? .x10 = some c.ctx ∧
      t.regs.get? .x11 = some (stackBase c+112) ∧ t.regs.get? .x12 = some (stackBase c+128) ∧
      t.regs.get? .x5 = some 192#64 := by
  let u0 := stage c s 28 2
  let s1 := regStep c s 28 2 .x9 c.dest
  have step0 : (executeSite (.C_MV (r 9, r 11))).run u0 =
      .ok (.Retire_Success ()) (put u0 .x9 c.dest) := by
    exact moveCtx u0 _ ((read_put_other _ .nextPC .x11 _ (by decide)).trans dst)
  have obs0 : observeAt c.base s = some (atSite c.base 28,none,none) := by
    have pc : s.regs.get? .PC = some (atSite c.base 28) := f0.pc
    simp only [observeAt,pc,Bind.bind,Option.bind,offsetAt c.base 28 (by decide)]
    rfl
  have d0 : DecodedAt c s 28 2 (.C_MV (r 9, r 11)) :=
    .compressed _ (by decide) (by
      exact decode28 s (zca e f0.stable))
  obtain ⟨t0,f1⟩ := regTrace (reg := .x9) (value := c.dest) e f0 (by decide)
    d0 (by decide) (by decide) (by decide) step0 obs0
  let u1 := stage c s1 30 2
  let s2 := regStep c s1 30 2 .x11 (stackBase c+112)
  have step1 : (executeSite (.C_ADDI4SPN (cr 3, 28))).run u1 =
      .ok (.Retire_Success ()) (put u1 .x11 (stackBase c+112)) := by
    change (execute_ITYPE 112 (r 2) (r 11) .ADDI).run u1 = _
    exact add_immediate _ _ _ _ (read2 _ _ ((read_put_other _ .nextPC .x2 _ (by decide)).trans f1.sp)) (write11 _ _)
  have obs1 : observeAt c.base s1 = some (atSite c.base 30,none,none) := by
    have pc : s1.regs.get? .PC = some (atSite c.base 30) := f1.pc
    simp only [observeAt,pc,Bind.bind,Option.bind,offsetAt c.base 30 (by decide)]
    rfl
  have d1 : DecodedAt c s1 30 2 (.C_ADDI4SPN (cr 3, 28)) :=
    .compressed _ (by decide) (by
      exact decode30 s1 (zca e f1.stable))
  obtain ⟨t1,f2⟩ := regTrace (reg := .x11) (value := (stackBase c+112)) e f1 (by decide)
    d1 (by decide) (by decide) (by decide) step1 obs1
  let u2 := stage c s2 32 4
  let s3 := regStep c s2 32 4 .x12 (stackBase c+128)
  have step2 : (executeSite (.ITYPE (16, r 11, r 12, .ADDI))).run u2 =
      .ok (.Retire_Success ()) (put u2 .x12 (stackBase c+128)) := by
    have arg : u2.regs.get? .x11 = some (stackBase c+112) := by
      simp (disch := decide) only [u2,s2,regStep,stage,read_put_other,read_put]
    change (execute_ITYPE 16 (r 11) (r 12) .ADDI).run u2 = _
    refine add_immediate _ _ _ _ (read11 _ _ arg) ?_
    rw [BitVec.add_assoc]
    exact write12 _ _
  have obs2 : observeAt c.base s2 = some (atSite c.base 32,none,none) := by
    have pc : s2.regs.get? .PC = some (atSite c.base 32) := f2.pc
    simp only [observeAt,pc,Bind.bind,Option.bind,offsetAt c.base 32 (by decide)]
    rfl
  have d2 : DecodedAt c s2 32 4 (.ITYPE (16, r 11, r 12, .ADDI)) :=
    .full _ (by decide) (by
      rw [wordAt _ _ _ (by decide)]
      exact decode32 s2 (noLanding e f2.stable))
  obtain ⟨t2,f3⟩ := regTrace (reg := .x12) (value := (stackBase c+128)) e f2 (by decide)
    d2 (by decide) (by decide) (by decide) step2 obs2
  let u3 := stage c s3 36 4
  let s4 := regStep c s3 36 4 .x5 192#64
  have step3 : (executeSite (.ITYPE (192, r 0, r 5, .ADDI))).run u3 =
      .ok (.Retire_Success ()) (put u3 .x5 192#64) := by
    change (execute_ITYPE 192 (r 0) (r 5) .ADDI).run u3 = _
    refine add_immediate _ _ _ 0 rfl ?_
    exact write5 _ _
  have obs3 : observeAt c.base s3 = some (atSite c.base 36,none,none) := by
    have pc : s3.regs.get? .PC = some (atSite c.base 36) := f3.pc
    simp only [observeAt,pc,Bind.bind,Option.bind,offsetAt c.base 36 (by decide)]
    rfl
  have d3 : DecodedAt c s3 36 4 (.ITYPE (192, r 0, r 5, .ADDI)) :=
    .full _ (by decide) (by
      rw [wordAt _ _ _ (by decide)]
      exact decode36 s3 (noLanding e f3.stable))
  obtain ⟨t3,f4⟩ := regTrace (reg := .x5) (value := 192#64) e f3 (by decide)
    d3 (by decide) (by decide) (by decide) step3 obs3

  refine ⟨s4,t0.append (t1.append (t2.append t3)),f4,?_⟩
  simp (disch := decide) only [s4,s3,s2,s1,regStep,stage,read_put_other,read_put,src, and_self]

end Quic.StateSize.RISCV64
