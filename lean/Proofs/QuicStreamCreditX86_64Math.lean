import Proofs.QuicStreamCreditX86_64Guard

namespace Quic.StreamCredit.X86_64
open X86 Baseline

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

inductive Side where | stream | connection

def Side.math : Side → Nat
  | .stream => 50
  | .connection => 115

def Side.skip : Side → Nat
  | .stream => 97
  | .connection => 166

def Side.thresholdJump : Side → Nat
  | .stream => 22
  | .connection => 26

def Side.limitJump : Side → Nat
  | .stream => 17
  | .connection => 21

def Side.mathDest (side : Side) (w : Word) (c : Credit) : Nat :=
  if threshold w c ∧ c.advertised < candidate w c then side.math + 30 else side.skip

def Side.mathTrace (side : Side) (b : Address) (w : Word) (c : Credit) : List Access :=
  let i := side.math
  [plain b i 3, plain b (i+3) 3, plain b (i+6) 3, plain b (i+9) 3, plain b (i+12) 2] ++
    (if c.consumed + w ≤ maxWord then [] else [plain b (i+14) 3]) ++
    [plain b (i+17) 3, plain b (i+20) 3, plain b (i+23) 2] ++
    (if threshold w c then [plain b (i+25) 3, plain b (i+28) 2] else [])

theorem preserved_trans {s t u : Cpu} (st : preserved s t) (tu : preserved t u) :
    preserved s u := by
  refine ⟨fun i a c r8 r9 r10 r11 rsp =>
    (tu.1 i a c r8 r9 r10 r11 rsp).trans (st.1 i a c r8 r9 r10 r11 rsp),
    tu.2.1.trans st.2.1, tu.2.2.1.trans st.2.2.1, ?_⟩
  rw [← st.2.2.2, ← tu.2.2.2]

theorem mathBlock (d : Side) (b r : Address) (s : Cpu)
    (ready : Ready b r s) (start : s.rip = address b d.math) (w : Word) (c : Credit)
    (windowReg : s.regs.rcx = w) (doneReg : s.regs.r8 = c.consumed)
    (maxReg : s.regs.r9 = c.advertised) (capReg : s.regs.r11 = maxWord) :
    ∃ t, Walk b r (d.mathTrace b w c) s t ∧
      t.rip = address b (d.mathDest w c) ∧ t.ms = none ∧ t.mem = s.mem ∧
      buffers t = buffers s ∧ t.regs.rsp = s.regs.rsp ∧ t.regs.rax = s.regs.rax ∧
      t.regs.r11 = maxWord ∧ t.regs.r8 = candidate w c ∧ preserved s t := by
  let i := d.math
  let remain := c.advertised - c.consumed
  let sum := c.consumed + w
  let half := w >>> (1 : Nat)
  let q1 := move s .r10 c.advertised (address b (i+3))
  let q2 := move (flagsAt q1 (Flags.sub .q c.advertised c.consumed q1.flags) (address b (i+6)))
    .r10 remain (address b (i+6))
  let q3 := move (flagsAt q2 (Flags.add .q c.consumed w q2.flags) (address b (i+9)))
    .r8 sum (address b (i+9))
  let q4 := flagsAt q3 (Flags.sub .q sum maxWord q3.flags) (address b (i+12))
  have w0 : Walk b r [plain b i 3] s q1 := by
    apply atStep ready (off := i) start (bs := [0x4d,0x89,0xca])
      (op := ⟨.mov .q (.reg .r10) (.reg .r9),3⟩) (by cases d <;> first | exact List.getElem_mem (l := sites) (n := 9) (by decide) | exact List.getElem_mem (l := sites) (n := 26) (by decide))
    · simp [observe, plain, start, i]
    · rw [mov s .r10 .r9 3 ready.live, start, address_add]
      simp only [q1, Regs.get, maxReg, i]
  have w1 : Walk b r [plain b (i+3) 3] q1 q2 := by
    apply atStep (ready.same (t := q1) rfl rfl) (off := (i+3)) rfl (bs := [0x4d,0x29,0xc2])
      (op := ⟨.bin .sub .q (.reg .r10) (.reg .r8),3⟩) (by cases d <;> first | exact List.getElem_mem (l := sites) (n := 10) (by decide) | exact List.getElem_mem (l := sites) (n := 27) (by decide))
    · rfl
    · rw [sub q1 .r10 .r8 3 ready.live]
      have pc : q1.rip = address b (i+3) := rfl
      rw [pc, address_add]
      simp [q2, q1, remain, move, Regs.get, Regs.set, doneReg, Nat.add_assoc]
  have w2 : Walk b r [plain b (i+6) 3] q2 q3 := by
    apply atStep (ready.same (t := q2) rfl rfl) (off := (i+6)) rfl (bs := [0x49,0x01,0xc8])
      (op := ⟨.bin .add .q (.reg .r8) (.reg .rcx),3⟩) (by cases d <;> first | exact List.getElem_mem (l := sites) (n := 11) (by decide) | exact List.getElem_mem (l := sites) (n := 28) (by decide))
    · rfl
    · rw [add q2 .r8 .rcx 3 ready.live]
      have pc : q2.rip = address b (i+6) := rfl
      rw [pc, address_add]
      simp [q3, q2, q1, sum, move, flagsAt, Regs.get, Regs.set, doneReg, windowReg, Nat.add_assoc]
  have w3 : Walk b r [plain b (i+9) 3] q3 q4 := by
    apply atStep (ready.same (t := q3) rfl rfl) (off := (i+9)) rfl (bs := [0x4d,0x39,0xd8])
      (op := ⟨.bin .cmp .q (.reg .r8) (.reg .r11),3⟩) (by cases d <;> first | exact List.getElem_mem (l := sites) (n := 12) (by decide) | exact List.getElem_mem (l := sites) (n := 29) (by decide))
    · rfl
    · rw [cmp q3 .r8 .r11 3 ready.live]
      have pc : q3.rip = address b (i+9) := rfl
      rw [pc, address_add]
      simp [q4, q3, q2, q1, move, flagsAt, Regs.get, Regs.set, capReg, Nat.add_assoc]
  let q6 := move q4 .r8 (candidate w c) (address b (i+17))
  have capWalk : Walk b r ([plain b (i+12) 2] ++
      if sum ≤ maxWord then [] else [plain b (i+14) 3]) q4 q6 := by
    let q5 := pcAt q4 (address b (if sum ≤ maxWord then i+17 else i+14))
    have bit : Cc.eval .be q4.flags = decide (sum ≤ maxWord) := jbe_true _ _ _
    have branchCap : Walk b r [plain b (i+12) 2] q4 q5 := by
      apply atStep (ready.same (t := q4) rfl rfl) (off := i+12) rfl
        (bs := [0x76,3]) (op := ⟨.jcc .be (Int.ofNat 3),2⟩)
        (by cases d <;> first | exact List.getElem_mem (l := sites) (n := 13) (by decide) | exact List.getElem_mem (l := sites) (n := 30) (by decide))
      · rfl
      · rw [branch_at (off := i+12) (ready.same (t := q4) rfl rfl) rfl .be 2 3 (by cases d <;> decide), bit]
        by_cases h : sum ≤ maxWord <;> simp [q5, h, Nat.add_assoc]
    by_cases h : sum ≤ maxWord
    · have eq : q5 = q6 := by
        have clipped : candidate w c = sum := if_pos h
        simp only [q5, q6, h, if_true, clipped]
        cases hs : s.regs <;> rfl
      simpa only [h, if_true, List.append_nil, ← eq] using branchCap
    · have p5 : q5.rip = address b (i+14) := by simp only [q5, pcAt, h, if_false]
      have moveCap : Walk b r [plain b (i+14) 3] q5 q6 := by
        apply atStep (ready.same (t := q5) rfl rfl) p5 (bs := [0x4d,0x89,0xd8])
          (op := ⟨.mov .q (.reg .r8) (.reg .r11),3⟩)
          (by cases d <;> first | exact List.getElem_mem (l := sites) (n := 14) (by decide) | exact List.getElem_mem (l := sites) (n := 31) (by decide))
        · simp [observe, plain, p5]
        · rw [mov q5 .r8 .r11 3 ready.live, p5, address_add]
          have clipped : candidate w c = maxWord := if_neg h
          simp [q5, q6, q4, q3, q2, q1, move, flagsAt, pcAt, clipped, Regs.get, Regs.set, capReg]
      simpa only [h, if_false] using branchCap.append moveCap
  let q7 := pcAt (shiftOne q6 .rcx 3) (address b (i+20))
  have shiftWalk : Walk b r [plain b (i+17) 3] q6 q7 := by
    apply atStep (ready.same (t := q6) rfl rfl) (off := i+17) rfl (bs := [0x48,0xd1,0xe9])
      (op := ⟨.shift .shr .q (.reg .rcx) (.imm8 1),3⟩)
      (by cases d <;> first | exact List.getElem_mem (l := sites) (n := 15) (by decide) | exact List.getElem_mem (l := sites) (n := 32) (by decide))
    · rfl
    · rw [shr q6 .rcx 3 ready.live]
      have pc : q6.rip = address b (i+17) := rfl
      simp [q7, shiftOne, move, pcAt, pc, address_add, Nat.add_assoc]
  let q8 := flagsAt q7 (Flags.sub .q remain half q7.flags) (address b (i+23))
  have cmpWalk : Walk b r [plain b (i+20) 3] q7 q8 := by
    apply atStep (ready.same (t := q7) rfl rfl) (off := i+20) rfl (bs := [0x49,0x39,0xca])
      (op := ⟨.bin .cmp .q (.reg .r10) (.reg .rcx),3⟩)
      (by cases d <;> first | exact List.getElem_mem (l := sites) (n := 16) (by decide) | exact List.getElem_mem (l := sites) (n := 33) (by decide))
    · rfl
    · rw [cmp q7 .r10 .rcx 3 ready.live]
      have pc : q7.rip = address b (i+20) := rfl
      rw [pc, address_add]
      simp [q8, q7, q6, q4, q3, q2, q1, shiftOne, move, pcAt, flagsAt, Cpu.undefBit,
        Regs.get, Regs.set, windowReg, half, Nat.add_assoc]
  let q9 := pcAt q8 (address b (if threshold w c then i+25 else d.skip))
  have thresholdWalk : Walk b r [plain b (i+23) 2] q8 q9 := by
    apply atStep (ready.same (t := q8) rfl rfl) (off := i+23) rfl
      (bs := [0x77, UInt8.ofNat d.thresholdJump]) (op := ⟨.jcc .a (Int.ofNat d.thresholdJump),2⟩)
      (by cases d <;> first | exact List.getElem_mem (l := sites) (n := 17) (by decide) | exact List.getElem_mem (l := sites) (n := 34) (by decide))
    · rfl
    · rw [branch_at (off := i+23) (ready.same (t := q8) rfl rfl) rfl .a 2 d.thresholdJump (by cases d <;> decide)]
      change pcAt q8 (address b (if Cc.eval .a (Flags.sub .q remain half q7.flags) then
        i+23+2+d.thresholdJump else i+23+2)) = q9
      rw [ja_true]
      have opposite : half < remain ↔ ¬ threshold w c := by
        simp only [threshold, half, remain, BitVec.le_def, BitVec.lt_def]
        omega
      have target : i + 23 + 2 + d.thresholdJump = d.skip := by cases d <;> rfl
      rw [target]
      by_cases h : threshold w c
      · simp [q9, opposite, h, Nat.add_assoc]
      · simp [q9, opposite, h]
  have front := w0.append (w1.append (w2.append (w3.append (capWalk.append
    (shiftWalk.append (cmpWalk.append thresholdWalk))))))
  have keep (offset : Nat) : preserved s (pcAt q8 (address b offset)) := by
    refine ⟨?_, ?_, rfl, rfl⟩
    · intro reg rax rcx r8 r9 r10 r11 rsp
      cases reg <;> simp_all [q8, q7, q6, q4, q3, q2, q1, shiftOne,
        Cpu.undefBit, move, flagsAt, pcAt, Regs.get, Regs.set]
    · simp [q8, q7, q6, q4, q3, q2, q1, shiftOne, Cpu.undefBit, move, flagsAt, pcAt,
        Flags.sub, Flags.add, Flags.fromResult]
      rfl
  by_cases h : threshold w c
  · let q10 := flagsAt q9 (Flags.sub .q (candidate w c) c.advertised q9.flags) (address b (i+28))
    have p9 : q9.rip = address b (i+25) := by simp only [q9, pcAt, h, if_true]
    have limitCmp : Walk b r [plain b (i+25) 3] q9 q10 := by
      apply atStep (ready.same (t := q9) rfl rfl) p9 (bs := [0x4d,0x39,0xc8])
        (op := ⟨.bin .cmp .q (.reg .r8) (.reg .r9),3⟩)
        (by cases d <;> first | exact List.getElem_mem (l := sites) (n := 18) (by decide) | exact List.getElem_mem (l := sites) (n := 35) (by decide))
      · simp [observe, plain, p9]
      · rw [cmp q9 .r8 .r9 3 ready.live, p9, address_add]
        change flagsAt q9 (Flags.sub .q (candidate w c) s.regs.r9 q9.flags)
          (address b (i+25+3)) = q10
        rw [maxReg]
    let t := pcAt q10 (address b (d.mathDest w c))
    have limitBranch : Walk b r [plain b (i+28) 2] q10 t := by
      apply atStep (ready.same (t := q10) rfl rfl) (off := i+28) rfl
        (bs := [0x76, UInt8.ofNat d.limitJump]) (op := ⟨.jcc .be (Int.ofNat d.limitJump),2⟩)
        (by cases d <;> first | exact List.getElem_mem (l := sites) (n := 19) (by decide) | exact List.getElem_mem (l := sites) (n := 36) (by decide))
      · rfl
      · rw [branch_at (off := i+28) (ready.same (t := q10) rfl rfl) rfl .be 2 d.limitJump (by cases d <;> decide)]
        change pcAt q10 (address b (if Cc.eval .be (Flags.sub .q (candidate w c) c.advertised q9.flags)
          then i+28+2+d.limitJump else i+28+2)) = t
        rw [jbe_true]
        have opposite : candidate w c ≤ c.advertised ↔ ¬ c.advertised < candidate w c := by
          simp only [BitVec.le_def, BitVec.lt_def]
          omega
        have target : i+28+2+d.limitJump = d.skip := by cases d <;> rfl
        rw [target]
        by_cases hlim : c.advertised < candidate w c <;>
          simp [t, Side.mathDest, opposite, h, hlim, i, Nat.add_assoc]
    refine ⟨t, ?_, ?_⟩
    · simpa only [Side.mathTrace, i, sum, h, if_true, List.append_assoc, List.cons_append,
        List.nil_append] using front.append (limitCmp.append limitBranch)
    · refine ⟨rfl, ?_, rfl, rfl, rfl, rfl, ?_, rfl, ?_⟩
      · exact ready.live
      · change s.regs.r11 = maxWord
        exact capReg
      obtain ⟨regs, df, oracle, other⟩ := keep (if threshold w c then i+25 else d.skip)
      refine ⟨regs, ?_, oracle, other⟩
      have eq : t.flags.df = q9.flags.df := by simp [t, q10, pcAt, flagsAt, Flags.sub, Flags.fromResult]
      exact eq.trans df
  · refine ⟨q9, ?_, ?_⟩
    · simpa only [Side.mathTrace, i, sum, h, if_false, List.append_nil, List.append_assoc,
        List.cons_append, List.nil_append] using front
    · refine ⟨?_, ?_, rfl, rfl, rfl, rfl, ?_, rfl, keep _⟩
      · simp only [q9, pcAt, Side.mathDest, h, false_and, if_false]
      · exact ready.live
      · change s.regs.r11 = maxWord
        exact capReg

end Quic.StreamCredit.X86_64
