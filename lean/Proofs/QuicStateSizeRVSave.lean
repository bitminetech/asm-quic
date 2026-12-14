import Proofs.QuicStateSizeRVStack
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
set_option maxHeartbeats 1000000




variable {c : Context} {n : Load .linuxRV}

theorem allocate (e : Entry c n) :
    ∃ t, Fetched c.base c.entry [(atSite c.base 0, none, none)] t ∧
      Ready c n t 0 2 false ∧ t.regs.get? .x10 = some c.ctx ∧ t.regs.get? .x11 = some c.dest ∧
        t.regs.get? .x1 = c.entry.regs.get? .x1 ∧ t.regs.get? .x9 = c.entry.regs.get? .x9 := by
  have init : StateOK c n c.entry 0 false :=
    ⟨⟨fun _ _ => rfl, fun _ _ => rfl⟩, fun i hi => by omega,
      fun _ _ _ => rfl,fun bad => by contradiction⟩
  let p := atSite c.base 2
  let u := put c.entry .nextPC p
  let v := put u .x2 (stackBase c)
  have fu : StateOK c n u 0 false := init.putReg _ _ (by decide)
  have fv : StateOK c n v 0 false := fu.putReg _ _ (by decide)
  have sp : u.regs.get? .x2 = some c.stack :=
    (read_put_other _ .nextPC .x2 _ (by decide)).trans e.sp
  have effect : (executeSite (.C_ADDI16SP (-10))).run u = .ok (.Retire_Success ()) v := by
    change (execute_ITYPE (-160) (r 2) (r 2) .ADDI).run u = _
    refine add_immediate _ _ _ _ (read2 _ _ sp) ?_
    change (wX_bits (r 2) (c.stack + (-160 : Address))).run u = _
    rw [← BitVec.sub_eq_add_neg]
    exact write2 _ _
  have pc : c.entry.regs.get? .PC = some (atSite c.base 0) := by simpa [atSite] using e.pc
  have dec : DecodedAt c c.entry 0 2 (.C_ADDI16SP (-10)) :=
    .compressed _ (by decide) (decode0 _ (zca e init.stable))
  have obs : observeAt c.base c.entry = some (atSite c.base 0,none,none) := by
    simp only [observeAt,pc,Bind.bind,Option.bind,offsetAt _ 0 (by decide)]
    rfl
  have npc : v.regs.get? .nextPC = some p :=
    (read_put_other _ .x2 .nextPC _ (by decide)).trans (read_put _ _ _)
  refine ⟨put v .PC p,.next obs (retireAt e init.stable pc (by decide) dec effect npc) (.done _),
    ⟨fv.putReg .PC _ (by decide),read_put _ _ _,?_⟩,?_⟩
  · exact (read_put_other _ .PC .x2 _ (by decide)).trans (read_put _ _ _)
  · simp (disch := decide) only [u,v,read_put_other,e.ctx,e.result,and_self]

theorem known0 (e : Entry c n) :
    c.entry.regs.get? .x1 = some (spill c 0) := by
  obtain ⟨v,hv⟩ := e.definedRegs .x1 (by decide)
  change c.entry.regs.get? .x1 = some ((c.entry.regs.get? .x1).getD 0)
  rw [hv]; rfl

theorem known1 (e : Entry c n) :
    c.entry.regs.get? .x8 = some (spill c 1) := by
  obtain ⟨v,hv⟩ := e.definedRegs .x8 (by decide)
  change c.entry.regs.get? .x8 = some ((c.entry.regs.get? .x8).getD 0)
  rw [hv]; rfl

theorem known2 (e : Entry c n) :
    c.entry.regs.get? .x9 = some (spill c 2) := by
  obtain ⟨v,hv⟩ := e.definedRegs .x9 (by decide)
  change c.entry.regs.get? .x9 = some ((c.entry.regs.get? .x9).getD 0)
  rw [hv]; rfl

theorem known3 (e : Entry c n) :
    c.entry.regs.get? .x18 = some (spill c 3) := by
  obtain ⟨v,hv⟩ := e.definedRegs .x18 (by decide)
  change c.entry.regs.get? .x18 = some ((c.entry.regs.get? .x18).getD 0)
  rw [hv]; rfl

theorem known4 (e : Entry c n) :
    c.entry.regs.get? .x19 = some (spill c 4) := by
  obtain ⟨v,hv⟩ := e.definedRegs .x19 (by decide)
  change c.entry.regs.get? .x19 = some ((c.entry.regs.get? .x19).getD 0)
  rw [hv]; rfl

theorem known5 (e : Entry c n) :
    c.entry.regs.get? .x20 = some (spill c 5) := by
  obtain ⟨v,hv⟩ := e.definedRegs .x20 (by decide)
  change c.entry.regs.get? .x20 = some ((c.entry.regs.get? .x20).getD 0)
  rw [hv]; rfl

theorem known6 (e : Entry c n) :
    c.entry.regs.get? .x21 = some (spill c 6) := by
  obtain ⟨v,hv⟩ := e.definedRegs .x21 (by decide)
  change c.entry.regs.get? .x21 = some ((c.entry.regs.get? .x21).getD 0)
  rw [hv]; rfl

theorem known7 (e : Entry c n) :
    c.entry.regs.get? .x22 = some (spill c 7) := by
  obtain ⟨v,hv⟩ := e.definedRegs .x22 (by decide)
  change c.entry.regs.get? .x22 = some ((c.entry.regs.get? .x22).getD 0)
  rw [hv]; rfl

theorem known8 (e : Entry c n) :
    c.entry.regs.get? .x23 = some (spill c 8) := by
  obtain ⟨v,hv⟩ := e.definedRegs .x23 (by decide)
  change c.entry.regs.get? .x23 = some ((c.entry.regs.get? .x23).getD 0)
  rw [hv]; rfl

theorem known9 (e : Entry c n) :
    c.entry.regs.get? .x24 = some (spill c 9) := by
  obtain ⟨v,hv⟩ := e.definedRegs .x24 (by decide)
  change c.entry.regs.get? .x24 = some ((c.entry.regs.get? .x24).getD 0)
  rw [hv]; rfl

theorem known10 (e : Entry c n) :
    c.entry.regs.get? .x25 = some (spill c 10) := by
  obtain ⟨v,hv⟩ := e.definedRegs .x25 (by decide)
  change c.entry.regs.get? .x25 = some ((c.entry.regs.get? .x25).getD 0)
  rw [hv]; rfl

theorem known11 (e : Entry c n) :
    c.entry.regs.get? .x26 = some (spill c 11) := by
  obtain ⟨v,hv⟩ := e.definedRegs .x26 (by decide)
  change c.entry.regs.get? .x26 = some ((c.entry.regs.get? .x26).getD 0)
  rw [hv]; rfl

theorem known12 (e : Entry c n) :
    c.entry.regs.get? .x27 = some (spill c 12) := by
  obtain ⟨v,hv⟩ := e.definedRegs .x27 (by decide)
  change c.entry.regs.get? .x27 = some ((c.entry.regs.get? .x27).getD 0)
  rw [hv]; rfl


def preTrace (c : Context) : List TraceEvent :=
  (atSite c.base 0,none,none) :: [saveEvent c 0, saveEvent c 1, saveEvent c 2, saveEvent c 3,
   saveEvent c 4, saveEvent c 5, saveEvent c 6, saveEvent c 7,
   saveEvent c 8, saveEvent c 9, saveEvent c 10, saveEvent c 11,
   saveEvent c 12]

theorem prologue (e : Entry c n) :
    ∃ s, Fetched c.base c.entry (preTrace c) s ∧ Ready c n s 13 28 false ∧
      s.regs.get? .x10 = some c.ctx ∧ s.regs.get? .x11 = some c.dest := by
  obtain ⟨s0,t0,f0,x0,arg,ra,r9⟩ := allocate e
  have src0 : (rX_bits (r 1)).run (stage c s0 2 2) =
      .ok (spill c 0) (stage c s0 2 2) :=
    read1 _ _ (by simp (disch := decide) only [stage,read_put_other,ra,known0 e])
  obtain ⟨t2,f1,x1⟩ := saveTrace (k := 0) e f0 (by decide) (by decide)
    (r 1) 0 (.C_SDSP (0, r 1))
    (.compressed _ (by decide) (decode2 _ (zca e f0.stable))) rfl rfl src0
  let s1 := saveStep c s0 0
  have src1 : (rX_bits (r 8)).run (stage c s1 4 2) =
      .ok (spill c 1) (stage c s1 4 2) :=
    read8 _ _ (((f1.toStateOK.nextPC _ _).stable.1 _ (by decide)).trans (known1 e))
  obtain ⟨t4,f2,x2⟩ := saveTrace (k := 1) e f1 (by decide) (by decide)
    (r 8) 8 (.C_SDSP (1, r 8))
    (.compressed _ (by decide) (decode4 _ (zca e f1.stable))) rfl rfl src1
  let s2 := saveStep c s1 1
  have src2 : (rX_bits (r 9)).run (stage c s2 6 2) =
      .ok (spill c 2) (stage c s2 6 2) :=
    read9 _ _ (by simp (disch := decide) only [stage,s2,s1,saveStep,wordRegs,read_put_other,r9,known2 e])
  obtain ⟨t6,f3,x3⟩ := saveTrace (k := 2) e f2 (by decide) (by decide)
    (r 9) 16 (.C_SDSP (2, r 9))
    (.compressed _ (by decide) (decode6 _ (zca e f2.stable))) rfl rfl src2
  let s3 := saveStep c s2 2
  have src3 : (rX_bits (r 18)).run (stage c s3 8 2) =
      .ok (spill c 3) (stage c s3 8 2) :=
    read18 _ _ (((f3.toStateOK.nextPC _ _).stable.1 _ (by decide)).trans (known3 e))
  obtain ⟨t8,f4,x4⟩ := saveTrace (k := 3) e f3 (by decide) (by decide)
    (r 18) 24 (.C_SDSP (3, r 18))
    (.compressed _ (by decide) (decode8 _ (zca e f3.stable))) rfl rfl src3
  let s4 := saveStep c s3 3
  have src4 : (rX_bits (r 19)).run (stage c s4 10 2) =
      .ok (spill c 4) (stage c s4 10 2) :=
    read19 _ _ (((f4.toStateOK.nextPC _ _).stable.1 _ (by decide)).trans (known4 e))
  obtain ⟨t10,f5,x5⟩ := saveTrace (k := 4) e f4 (by decide) (by decide)
    (r 19) 32 (.C_SDSP (4, r 19))
    (.compressed _ (by decide) (decode10 _ (zca e f4.stable))) rfl rfl src4
  let s5 := saveStep c s4 4
  have src5 : (rX_bits (r 20)).run (stage c s5 12 2) =
      .ok (spill c 5) (stage c s5 12 2) :=
    read20 _ _ (((f5.toStateOK.nextPC _ _).stable.1 _ (by decide)).trans (known5 e))
  obtain ⟨t12,f6,x6⟩ := saveTrace (k := 5) e f5 (by decide) (by decide)
    (r 20) 40 (.C_SDSP (5, r 20))
    (.compressed _ (by decide) (decode12 _ (zca e f5.stable))) rfl rfl src5
  let s6 := saveStep c s5 5
  have src6 : (rX_bits (r 21)).run (stage c s6 14 2) =
      .ok (spill c 6) (stage c s6 14 2) :=
    read21 _ _ (((f6.toStateOK.nextPC _ _).stable.1 _ (by decide)).trans (known6 e))
  obtain ⟨t14,f7,x7⟩ := saveTrace (k := 6) e f6 (by decide) (by decide)
    (r 21) 48 (.C_SDSP (6, r 21))
    (.compressed _ (by decide) (decode14 _ (zca e f6.stable))) rfl rfl src6
  let s7 := saveStep c s6 6
  have src7 : (rX_bits (r 22)).run (stage c s7 16 2) =
      .ok (spill c 7) (stage c s7 16 2) :=
    read22 _ _ (((f7.toStateOK.nextPC _ _).stable.1 _ (by decide)).trans (known7 e))
  obtain ⟨t16,f8,x8⟩ := saveTrace (k := 7) e f7 (by decide) (by decide)
    (r 22) 56 (.C_SDSP (7, r 22))
    (.compressed _ (by decide) (decode16 _ (zca e f7.stable))) rfl rfl src7
  let s8 := saveStep c s7 7
  have src8 : (rX_bits (r 23)).run (stage c s8 18 2) =
      .ok (spill c 8) (stage c s8 18 2) :=
    read23 _ _ (((f8.toStateOK.nextPC _ _).stable.1 _ (by decide)).trans (known8 e))
  obtain ⟨t18,f9,x9⟩ := saveTrace (k := 8) e f8 (by decide) (by decide)
    (r 23) 64 (.C_SDSP (8, r 23))
    (.compressed _ (by decide) (decode18 _ (zca e f8.stable))) rfl rfl src8
  let s9 := saveStep c s8 8
  have src9 : (rX_bits (r 24)).run (stage c s9 20 2) =
      .ok (spill c 9) (stage c s9 20 2) :=
    read24 _ _ (((f9.toStateOK.nextPC _ _).stable.1 _ (by decide)).trans (known9 e))
  obtain ⟨t20,f10,x10⟩ := saveTrace (k := 9) e f9 (by decide) (by decide)
    (r 24) 72 (.C_SDSP (9, r 24))
    (.compressed _ (by decide) (decode20 _ (zca e f9.stable))) rfl rfl src9
  let s10 := saveStep c s9 9
  have src10 : (rX_bits (r 25)).run (stage c s10 22 2) =
      .ok (spill c 10) (stage c s10 22 2) :=
    read25 _ _ (((f10.toStateOK.nextPC _ _).stable.1 _ (by decide)).trans (known10 e))
  obtain ⟨t22,f11,x11⟩ := saveTrace (k := 10) e f10 (by decide) (by decide)
    (r 25) 80 (.C_SDSP (10, r 25))
    (.compressed _ (by decide) (decode22 _ (zca e f10.stable))) rfl rfl src10
  let s11 := saveStep c s10 10
  have src11 : (rX_bits (r 26)).run (stage c s11 24 2) =
      .ok (spill c 11) (stage c s11 24 2) :=
    read26 _ _ (((f11.toStateOK.nextPC _ _).stable.1 _ (by decide)).trans (known11 e))
  obtain ⟨t24,f12,x12⟩ := saveTrace (k := 11) e f11 (by decide) (by decide)
    (r 26) 88 (.C_SDSP (11, r 26))
    (.compressed _ (by decide) (decode24 _ (zca e f11.stable))) rfl rfl src11
  let s12 := saveStep c s11 11
  have src12 : (rX_bits (r 27)).run (stage c s12 26 2) =
      .ok (spill c 12) (stage c s12 26 2) :=
    read27 _ _ (((f12.toStateOK.nextPC _ _).stable.1 _ (by decide)).trans (known12 e))
  obtain ⟨t26,f13,x13⟩ := saveTrace (k := 12) e f12 (by decide) (by decide)
    (r 27) 96 (.C_SDSP (12, r 27))
    (.compressed _ (by decide) (decode26 _ (zca e f12.stable))) rfl rfl src12
  let s13 := saveStep c s12 12
  refine ⟨s13,t0.append (t2.append (t4.append (t6.append (t8.append (t10.append (t12.append (t14.append (t16.append (t18.append (t20.append (t22.append (t24.append (t26))))))))))))),f13,
    x13.trans (x12.trans (x11.trans (x10.trans (x9.trans (x8.trans (x7.trans (x6.trans (x5.trans (x4.trans (x3.trans (x2.trans (x1.trans (x0))))))))))))),?_⟩
  simp (disch := decide) only [s13,s12,s11,s10,s9,s8,s7,s6,s5,s4,s3,s2,s1,saveStep,wordRegs,read_put_other,arg]

end Quic.StateSize.RISCV64
