import Proofs.QuicOnStreamFrameRISCV64Restore

noncomputable section
namespace Quic.OnStreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {m : Bytes}

set_option linter.unusedSimpArgs false
set_option maxRecDepth 50000

def exitLog (p : Buffers) : List Event :=
  [⟨p.entry + 182, 2, [(.read, frameBase p + 0, 8)]⟩,
   ⟨p.entry + 184, 4, [(.read, frameBase p + 8, 8)]⟩,
   ⟨p.entry + 186, 2, [(.read, frameBase p + 16, 8)]⟩,
   ⟨p.entry + 188, 4, [(.read, frameBase p + 24, 8)]⟩,
   ⟨p.entry + 190, 2, [(.read, frameBase p + 32, 8)]⟩,
   ⟨p.entry + 192, 4, [(.read, frameBase p + 40, 8)]⟩,
   ⟨p.entry + 194, 2, [(.read, frameBase p + 48, 8)]⟩,
   ⟨p.entry + 196, 4, [(.read, frameBase p + 56, 8)]⟩,
   ⟨p.entry + 198, 2, [(.read, frameBase p + 64, 8)]⟩,
   ⟨p.entry + 200, 4, [(.read, frameBase p + 72, 8)]⟩,
   ⟨p.entry + 202, 2, [(.read, frameBase p + 80, 8)]⟩,
   ⟨p.entry + 204, 4, [(.read, frameBase p + 88, 8)]⟩,
   ⟨p.entry + 206, 2, [(.read, frameBase p + 96, 8)]⟩,
   ⟨p.entry + 208, 4, []⟩,
   ⟨p.entry + 210, 2, []⟩]

theorem restore_exit {code : Address} (e : Loaded load a) (c : Epilogue a m s) (pc : s.regs.get? .PC = some (address (buffers a).entry 182)) (result : HasWord s 10 code) :
    ∃ t, Runs a (exitLog (buffers a)) s t ∧ Done code a m t ∧ bytes a t = bytes a s := by
  have p0 : At (a := a) load s 182 := c.atPC e pc
  have sp0 := c.sp
  have ra : a.initial.regs.get? .x1 = some (reg a.initial .x1) := by simp [reg,e.returning,e.located.returning]
  let u1 := regStep load.actualEntry 182 s 1 (saved a)[0]!
  obtain ⟨run0,next0,val0⟩ := restore_step e c p0 (by decide)
    (n := 1) (i := 0) (by simp [saved]) (validReg _ (by decide)) sp0 rfl 0 rfl rfl
    (ra)
  have p1 : At (a := a) load u1 184 := next0
  have sp1 : HasWord u1 2 (frameBase (buffers a)) := sp0.regKeep (by decide)
  let u2 := regStep load.actualEntry 184 u1 8 (saved a)[1]!
  obtain ⟨run1,next1,val1⟩ := restore_step e c p1 (by decide)
    (n := 8) (i := 1) (by simp [saved]) (validReg _ (by decide)) sp1 rfl 8 rfl rfl
    (initial_reg e .x8 (by decide))
  have p2 : At (a := a) load u2 186 := next1
  have sp2 : HasWord u2 2 (frameBase (buffers a)) := sp1.regKeep (by decide)
  let u3 := regStep load.actualEntry 186 u2 9 (saved a)[2]!
  obtain ⟨run2,next2,val2⟩ := restore_step e c p2 (by decide)
    (n := 9) (i := 2) (by simp [saved]) (validReg _ (by decide)) sp2 rfl 16 rfl rfl
    (initial_reg e .x9 (by decide))
  have p3 : At (a := a) load u3 188 := next2
  have sp3 : HasWord u3 2 (frameBase (buffers a)) := sp2.regKeep (by decide)
  let u4 := regStep load.actualEntry 188 u3 18 (saved a)[3]!
  obtain ⟨run3,next3,val3⟩ := restore_step e c p3 (by decide)
    (n := 18) (i := 3) (by simp [saved]) (validReg _ (by decide)) sp3 rfl 24 rfl rfl
    (initial_reg e .x18 (by decide))
  have p4 : At (a := a) load u4 190 := next3
  have sp4 : HasWord u4 2 (frameBase (buffers a)) := sp3.regKeep (by decide)
  let u5 := regStep load.actualEntry 190 u4 19 (saved a)[4]!
  obtain ⟨run4,next4,val4⟩ := restore_step e c p4 (by decide)
    (n := 19) (i := 4) (by simp [saved]) (validReg _ (by decide)) sp4 rfl 32 rfl rfl
    (initial_reg e .x19 (by decide))
  have p5 : At (a := a) load u5 192 := next4
  have sp5 : HasWord u5 2 (frameBase (buffers a)) := sp4.regKeep (by decide)
  let u6 := regStep load.actualEntry 192 u5 20 (saved a)[5]!
  obtain ⟨run5,next5,val5⟩ := restore_step e c p5 (by decide)
    (n := 20) (i := 5) (by simp [saved]) (validReg _ (by decide)) sp5 rfl 40 rfl rfl
    (initial_reg e .x20 (by decide))
  have p6 : At (a := a) load u6 194 := next5
  have sp6 : HasWord u6 2 (frameBase (buffers a)) := sp5.regKeep (by decide)
  let u7 := regStep load.actualEntry 194 u6 21 (saved a)[6]!
  obtain ⟨run6,next6,val6⟩ := restore_step e c p6 (by decide)
    (n := 21) (i := 6) (by simp [saved]) (validReg _ (by decide)) sp6 rfl 48 rfl rfl
    (initial_reg e .x21 (by decide))
  have p7 : At (a := a) load u7 196 := next6
  have sp7 : HasWord u7 2 (frameBase (buffers a)) := sp6.regKeep (by decide)
  let u8 := regStep load.actualEntry 196 u7 22 (saved a)[7]!
  obtain ⟨run7,next7,val7⟩ := restore_step e c p7 (by decide)
    (n := 22) (i := 7) (by simp [saved]) (validReg _ (by decide)) sp7 rfl 56 rfl rfl
    (initial_reg e .x22 (by decide))
  have p8 : At (a := a) load u8 198 := next7
  have sp8 : HasWord u8 2 (frameBase (buffers a)) := sp7.regKeep (by decide)
  let u9 := regStep load.actualEntry 198 u8 23 (saved a)[8]!
  obtain ⟨run8,next8,val8⟩ := restore_step e c p8 (by decide)
    (n := 23) (i := 8) (by simp [saved]) (validReg _ (by decide)) sp8 rfl 64 rfl rfl
    (initial_reg e .x23 (by decide))
  have p9 : At (a := a) load u9 200 := next8
  have sp9 : HasWord u9 2 (frameBase (buffers a)) := sp8.regKeep (by decide)
  let u10 := regStep load.actualEntry 200 u9 24 (saved a)[9]!
  obtain ⟨run9,next9,val9⟩ := restore_step e c p9 (by decide)
    (n := 24) (i := 9) (by simp [saved]) (validReg _ (by decide)) sp9 rfl 72 rfl rfl
    (initial_reg e .x24 (by decide))
  have p10 : At (a := a) load u10 202 := next9
  have sp10 : HasWord u10 2 (frameBase (buffers a)) := sp9.regKeep (by decide)
  let u11 := regStep load.actualEntry 202 u10 25 (saved a)[10]!
  obtain ⟨run10,next10,val10⟩ := restore_step e c p10 (by decide)
    (n := 25) (i := 10) (by simp [saved]) (validReg _ (by decide)) sp10 rfl 80 rfl rfl
    (initial_reg e .x25 (by decide))
  have p11 : At (a := a) load u11 204 := next10
  have sp11 : HasWord u11 2 (frameBase (buffers a)) := sp10.regKeep (by decide)
  let u12 := regStep load.actualEntry 204 u11 26 (saved a)[11]!
  obtain ⟨run11,next11,val11⟩ := restore_step e c p11 (by decide)
    (n := 26) (i := 11) (by simp [saved]) (validReg _ (by decide)) sp11 rfl 88 rfl rfl
    (initial_reg e .x26 (by decide))
  have p12 : At (a := a) load u12 206 := next11
  have sp12 : HasWord u12 2 (frameBase (buffers a)) := sp11.regKeep (by decide)
  let u13 := regStep load.actualEntry 206 u12 27 (saved a)[12]!
  obtain ⟨run12,next12,val12⟩ := restore_step e c p12 (by decide)
    (n := 27) (i := 12) (by simp [saved]) (validReg _ (by decide)) sp12 rfl 96 rfl rfl
    (initial_reg e .x27 (by decide))
  have p13 : At (a := a) load u13 208 := next12
  have sp13 : HasWord u13 2 (frameBase (buffers a)) := sp12.regKeep (by decide)
  have adjust := one_addi e p13 (by decide) (src := 2) (dst := 2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall])
    _ sp13 144 rfl
  have eq : frameBase (buffers a) + sign_extend (m := 64) (144 : BitVec 12) = (buffers a).sp := by
    change (buffers a).sp - 144 + 144 = _
    bv_omega
  rw [eq] at adjust
  let u14 := regStep load.actualEntry 208 u13 2 (buffers a).sp
  have p14 : At (a := a) load u14 210 := adjust.2
  have sp14 : HasWord u14 2 (buffers a).sp := word_set (validReg _ (by decide)) _
  have keep1 : HasWord u14 1 (reg a.initial .x1) :=
    (((((((((((((val0.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have keep8 : HasWord u14 8 (reg a.initial .x8) :=
    ((((((((((((val1.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have keep9 : HasWord u14 9 (reg a.initial .x9) :=
    (((((((((((val2.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have keep18 : HasWord u14 18 (reg a.initial .x18) :=
    ((((((((((val3.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have keep19 : HasWord u14 19 (reg a.initial .x19) :=
    (((((((((val4.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have keep20 : HasWord u14 20 (reg a.initial .x20) :=
    ((((((((val5.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have keep21 : HasWord u14 21 (reg a.initial .x21) :=
    (((((((val6.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have keep22 : HasWord u14 22 (reg a.initial .x22) :=
    ((((((val7.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have keep23 : HasWord u14 23 (reg a.initial .x23) :=
    (((((val8.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have keep24 : HasWord u14 24 (reg a.initial .x24) :=
    ((((val9.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have keep25 : HasWord u14 25 (reg a.initial .x25) :=
    (((val10.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have keep26 : HasWord u14 26 (reg a.initial .x26) :=
    ((val11.regKeep (by decide)).regKeep (by decide))
  have keep27 : HasWord u14 27 (reg a.initial .x27) :=
    (val12.regKeep (by decide))
  have keep10 : HasWord u14 10 code :=
    ((((((((((((((result.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have link : u14.regs.get? .x1 = some (continuation load) := by
    have l : reg a.initial .x1 = continuation load := by simp [reg,e.returning,e.located.returning]
    rw [← l]
    exact word_seen keep1 (by decide)
  obtain ⟨back,pcFinal,frame⟩ := one_return e p14 (by decide) link rfl
  let t := jumpStep load.actualEntry 210 u14 (continuation load)
  have final : Done code a m t :=
    restored e c rfl frame pcFinal
      (jump_keeps keep10 (by decide) (by decide))
      (jump_keeps sp14 (by decide) (by decide))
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
      (jump_keeps keep25 (by decide) (by decide))
      (jump_keeps keep26 (by decide) (by decide))
      (jump_keeps keep27 (by decide) (by decide))
  have path := ((((((((((((((run0.append run1).append run2).append run3).append run4).append run5).append run6).append run7).append run8).append run9).append run10).append run11).append run12).append adjust.1).append back)
  have log : exitLog (buffers a) =
      [observe (address load.actualEntry 182) 182 s,
       observe (address load.actualEntry 184) 184 u1,
       observe (address load.actualEntry 186) 186 u2,
       observe (address load.actualEntry 188) 188 u3,
       observe (address load.actualEntry 190) 190 u4,
       observe (address load.actualEntry 192) 192 u5,
       observe (address load.actualEntry 194) 194 u6,
       observe (address load.actualEntry 196) 196 u7,
       observe (address load.actualEntry 198) 198 u8,
       observe (address load.actualEntry 200) 200 u9,
       observe (address load.actualEntry 202) 202 u10,
       observe (address load.actualEntry 204) 204 u11,
       observe (address load.actualEntry 206) 206 u12,
       observe (address load.actualEntry 208) 208 u13,
       observe (address load.actualEntry 210) 210 u14] := by
    simp only [exitLog,observe,e.width,e.entry,List.drop_succ_cons,List.drop_zero,
      reg2 sp0, reg2 sp1, reg2 sp2, reg2 sp3, reg2 sp4, reg2 sp5, reg2 sp6, reg2 sp7, reg2 sp8, reg2 sp9, reg2 sp10, reg2 sp11, reg2 sp12, reg2 sp13]
    simp <;> repeat' first | rfl | constructor
  rw [log]
  exact ⟨t,path,final,rfl⟩

end Quic.OnStreamFrame.RISCV64
