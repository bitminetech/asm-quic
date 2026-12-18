import Proofs.QuicOnStopSendingRISCV64Restore

noncomputable section
namespace Quic.OnStopSending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStopSending.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {m : Bytes}

set_option linter.unusedSimpArgs false
set_option maxRecDepth 50000

def exitLog (p : Buffers) : List Event :=
  [⟨p.entry + 106, 2, [(.read, frameBase p + 0, 8)]⟩,
   ⟨p.entry + 108, 4, [(.read, frameBase p + 8, 8)]⟩,
   ⟨p.entry + 110, 2, [(.read, frameBase p + 16, 8)]⟩,
   ⟨p.entry + 112, 4, [(.read, frameBase p + 24, 8)]⟩,
   ⟨p.entry + 114, 2, [(.read, frameBase p + 32, 8)]⟩,
   ⟨p.entry + 116, 4, [(.read, frameBase p + 40, 8)]⟩,
   ⟨p.entry + 118, 2, [(.read, frameBase p + 48, 8)]⟩,
   ⟨p.entry + 120, 4, [(.read, frameBase p + 56, 8)]⟩,
   ⟨p.entry + 122, 2, [(.read, frameBase p + 64, 8)]⟩,
   ⟨p.entry + 124, 4, [(.read, frameBase p + 72, 8)]⟩,
   ⟨p.entry + 126, 2, []⟩,
   ⟨p.entry + 128, 4, []⟩]

theorem restore_exit {code : Address} (e : Loaded load a) (c : Epilogue a m s) (pc : s.regs.get? .PC = some (address (buffers a).entry 106)) (result : HasWord s 10 code) :
    ∃ t, Runs a (exitLog (buffers a)) s t ∧ Done code a m t ∧ bytes a t = bytes a s := by
  have p0 : At (a := a) load s 106 := c.atPC e pc
  have sp0 := c.sp
  have ra : a.initial.regs.get? .x1 = some (reg a.initial .x1) := by simp [reg,e.returning,e.located.returning]
  let u1 := regStep load.actualEntry 106 s 1 (saved a)[0]!
  obtain ⟨run0,next0,val0⟩ := restore_step e c p0 (by decide)
    (n := 1) (i := 0) (by simp [saved]) (validReg _ (by decide)) sp0 rfl 0 rfl rfl
    (ra)
  have p1 : At (a := a) load u1 108 := next0
  have sp1 : HasWord u1 2 (frameBase (buffers a)) := sp0.regKeep (by decide)
  let u2 := regStep load.actualEntry 108 u1 8 (saved a)[1]!
  obtain ⟨run1,next1,val1⟩ := restore_step e c p1 (by decide)
    (n := 8) (i := 1) (by simp [saved]) (validReg _ (by decide)) sp1 rfl 8 rfl rfl
    (initial_reg e .x8 (by decide))
  have p2 : At (a := a) load u2 110 := next1
  have sp2 : HasWord u2 2 (frameBase (buffers a)) := sp1.regKeep (by decide)
  let u3 := regStep load.actualEntry 110 u2 9 (saved a)[2]!
  obtain ⟨run2,next2,val2⟩ := restore_step e c p2 (by decide)
    (n := 9) (i := 2) (by simp [saved]) (validReg _ (by decide)) sp2 rfl 16 rfl rfl
    (initial_reg e .x9 (by decide))
  have p3 : At (a := a) load u3 112 := next2
  have sp3 : HasWord u3 2 (frameBase (buffers a)) := sp2.regKeep (by decide)
  let u4 := regStep load.actualEntry 112 u3 18 (saved a)[3]!
  obtain ⟨run3,next3,val3⟩ := restore_step e c p3 (by decide)
    (n := 18) (i := 3) (by simp [saved]) (validReg _ (by decide)) sp3 rfl 24 rfl rfl
    (initial_reg e .x18 (by decide))
  have p4 : At (a := a) load u4 114 := next3
  have sp4 : HasWord u4 2 (frameBase (buffers a)) := sp3.regKeep (by decide)
  let u5 := regStep load.actualEntry 114 u4 19 (saved a)[4]!
  obtain ⟨run4,next4,val4⟩ := restore_step e c p4 (by decide)
    (n := 19) (i := 4) (by simp [saved]) (validReg _ (by decide)) sp4 rfl 32 rfl rfl
    (initial_reg e .x19 (by decide))
  have p5 : At (a := a) load u5 116 := next4
  have sp5 : HasWord u5 2 (frameBase (buffers a)) := sp4.regKeep (by decide)
  let u6 := regStep load.actualEntry 116 u5 20 (saved a)[5]!
  obtain ⟨run5,next5,val5⟩ := restore_step e c p5 (by decide)
    (n := 20) (i := 5) (by simp [saved]) (validReg _ (by decide)) sp5 rfl 40 rfl rfl
    (initial_reg e .x20 (by decide))
  have p6 : At (a := a) load u6 118 := next5
  have sp6 : HasWord u6 2 (frameBase (buffers a)) := sp5.regKeep (by decide)
  let u7 := regStep load.actualEntry 118 u6 21 (saved a)[6]!
  obtain ⟨run6,next6,val6⟩ := restore_step e c p6 (by decide)
    (n := 21) (i := 6) (by simp [saved]) (validReg _ (by decide)) sp6 rfl 48 rfl rfl
    (initial_reg e .x21 (by decide))
  have p7 : At (a := a) load u7 120 := next6
  have sp7 : HasWord u7 2 (frameBase (buffers a)) := sp6.regKeep (by decide)
  let u8 := regStep load.actualEntry 120 u7 22 (saved a)[7]!
  obtain ⟨run7,next7,val7⟩ := restore_step e c p7 (by decide)
    (n := 22) (i := 7) (by simp [saved]) (validReg _ (by decide)) sp7 rfl 56 rfl rfl
    (initial_reg e .x22 (by decide))
  have p8 : At (a := a) load u8 122 := next7
  have sp8 : HasWord u8 2 (frameBase (buffers a)) := sp7.regKeep (by decide)
  let u9 := regStep load.actualEntry 122 u8 23 (saved a)[8]!
  obtain ⟨run8,next8,val8⟩ := restore_step e c p8 (by decide)
    (n := 23) (i := 8) (by simp [saved]) (validReg _ (by decide)) sp8 rfl 64 rfl rfl
    (initial_reg e .x23 (by decide))
  have p9 : At (a := a) load u9 124 := next8
  have sp9 : HasWord u9 2 (frameBase (buffers a)) := sp8.regKeep (by decide)
  let u10 := regStep load.actualEntry 124 u9 24 (saved a)[9]!
  obtain ⟨run9,next9,val9⟩ := restore_step e c p9 (by decide)
    (n := 24) (i := 9) (by simp [saved]) (validReg _ (by decide)) sp9 rfl 72 rfl rfl
    (initial_reg e .x24 (by decide))
  have p10 : At (a := a) load u10 126 := next9
  have sp10 : HasWord u10 2 (frameBase (buffers a)) := sp9.regKeep (by decide)
  have adjust := one_addi e p10 (by decide) (src := 2) (dst := 2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall])
    _ sp10 112 rfl
  have eq : frameBase (buffers a) + sign_extend (m := 64) (112 : BitVec 12) = (buffers a).sp := by
    change (buffers a).sp - 112 + 112 = _
    bv_omega
  rw [eq] at adjust
  let u11 := regStep load.actualEntry 126 u10 2 (buffers a).sp
  have p11 : At (a := a) load u11 128 := adjust.2
  have sp11 : HasWord u11 2 (buffers a).sp := word_set (validReg _ (by decide)) _
  have keep1 : HasWord u11 1 (reg a.initial .x1) :=
    ((((((((((val0.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have keep8 : HasWord u11 8 (reg a.initial .x8) :=
    (((((((((val1.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have keep9 : HasWord u11 9 (reg a.initial .x9) :=
    ((((((((val2.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have keep18 : HasWord u11 18 (reg a.initial .x18) :=
    (((((((val3.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have keep19 : HasWord u11 19 (reg a.initial .x19) :=
    ((((((val4.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have keep20 : HasWord u11 20 (reg a.initial .x20) :=
    (((((val5.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have keep21 : HasWord u11 21 (reg a.initial .x21) :=
    ((((val6.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have keep22 : HasWord u11 22 (reg a.initial .x22) :=
    (((val7.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have keep23 : HasWord u11 23 (reg a.initial .x23) :=
    ((val8.regKeep (by decide)).regKeep (by decide))
  have keep24 : HasWord u11 24 (reg a.initial .x24) :=
    (val9.regKeep (by decide))
  have keep10 : HasWord u11 10 code :=
    (((((((((((result.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have link : u11.regs.get? .x1 = some (continuation load) := by
    have l : reg a.initial .x1 = continuation load := by simp [reg,e.returning,e.located.returning]
    rw [← l]
    exact word_seen keep1 (by decide)
  obtain ⟨back,pcFinal,frame⟩ := one_return e p11 (by decide) link rfl
  let t := jumpStep load.actualEntry 128 u11 (continuation load)
  have final : Done code a m t :=
    restored e c rfl frame pcFinal
      (jump_keeps keep10 (by decide) (by decide))
      (jump_keeps sp11 (by decide) (by decide))
      (jump_keeps keep1 (by decide) (by decide))
      (jump_keeps keep9 (by decide) (by decide))
      (jump_keeps keep18 (by decide) (by decide))
      (jump_keeps keep19 (by decide) (by decide))
      (jump_keeps keep20 (by decide) (by decide))
      (jump_keeps keep21 (by decide) (by decide))
      (jump_keeps keep22 (by decide) (by decide))
      (jump_keeps keep8 (by decide) (by decide))
      (jump_keeps keep23 (by decide) (by decide))
      (jump_keeps keep24 (by decide) (by decide))
  have path := (((((((((((run0.append run1).append run2).append run3).append run4).append run5).append run6).append run7).append run8).append run9).append adjust.1).append back)
  have log : exitLog (buffers a) =
      [observe (address load.actualEntry 106) 106 s,
       observe (address load.actualEntry 108) 108 u1,
       observe (address load.actualEntry 110) 110 u2,
       observe (address load.actualEntry 112) 112 u3,
       observe (address load.actualEntry 114) 114 u4,
       observe (address load.actualEntry 116) 116 u5,
       observe (address load.actualEntry 118) 118 u6,
       observe (address load.actualEntry 120) 120 u7,
       observe (address load.actualEntry 122) 122 u8,
       observe (address load.actualEntry 124) 124 u9,
       observe (address load.actualEntry 126) 126 u10,
       observe (address load.actualEntry 128) 128 u11] := by
    simp only [exitLog,observe,e.width,e.entry,List.drop_succ_cons,List.drop_zero,
      reg2 sp0, reg2 sp1, reg2 sp2, reg2 sp3, reg2 sp4, reg2 sp5, reg2 sp6, reg2 sp7, reg2 sp8, reg2 sp9, reg2 sp10]
    simp <;> repeat' first | rfl | constructor
  rw [log]
  exact ⟨t,path,final,rfl⟩

end Quic.OnStopSending.RISCV64
