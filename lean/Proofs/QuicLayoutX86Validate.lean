import Proofs.QuicLayoutX86Core

namespace Quic.Layout.X86_64

open X86 Quic.Baseline Quic.Put24.Contract Registered

set_option maxRecDepth 8192
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

private theorem nextOffset (base : Address) (s : Cpu) (off len : Nat)
    (pc : s.rip = base + BitVec.ofNat 64 off) :
    s.rip + BitVec.ofNat 64 len = base + BitVec.ofNat 64 (off + len) := by
  rw [pc, BitVec.ofNat_add, BitVec.add_assoc]

/-- With both physical extents available, the core begins reading the config at offset 27. -/
theorem enterValidation {os : OS} {load : Load os.profile} {s : Cpu}
    (h : Entry os load s) (outputRoom : resultSize ≤ (key os load s).outputExtent)
    (inputRoom : configPrefix ≤ (key os load s).configExtent) :
    ∃ trace t, BeforeReturn load.actualEntry s trace t ∧ trace.length = 5 ∧
      t.rip = load.actualEntry + 27 ∧ t.mem = s.mem ∧ t.ms = none ∧
      t.regs = s.regs.set .rsi s.regs.rdx ∧ ambient t = ambient s := by
  let base := load.actualEntry
  let outSize := s.mem.readSize .q (s.regs.rsi + 8)
  let inSize := s.mem.readSize .q s.regs.rsi
  have outBound : ¬ outSize.toNat < (32 : Address).toNat := by
    simp only [key, publicView, resultSize, readWord_at] at outputRoom
    exact Nat.not_lt.mpr outputRoom
  have inBound : ¬ inSize.toNat < (192 : Address).toNat := by
    simp only [key, publicView, configPrefix, readWord_at] at inputRoom
    have zero : s.regs.rsi + (BitVec.ofNat 64 0) = s.regs.rsi := BitVec.add_zero _
    rw [zero] at inputRoom
    exact Nat.not_lt.mpr inputRoom
  let a := (s.setFlags (Flags.sub .q outSize 32 s.flags)).setRip (base + 5)
  let b := a.setRip (base + 11)
  let c := (b.setFlags (Flags.sub .q inSize 192 b.flags)).setRip (base + 18)
  let d := c.setRip (base + 24)
  let t := (d.setReg .q .rsi s.regs.rdx).setRip (base + 27)
  let cmpOut : Instr := ⟨.bin .cmp .q (.mem {base := some .rsi, disp := 8}) (.imm 32), 5⟩
  let cmpIn : Instr := ⟨.bin .cmp .q (.mem {base := some .rsi}) (.imm 192), 7⟩
  let move : Instr := ⟨.mov .q (.reg .rsi) (.reg .rdx),3⟩
  have start : s.rip = base + BitVec.ofNat 64 0 := by
    rw [show base + BitVec.ofNat 64 0 = base from BitVec.add_zero _]
    exact h.pc
  have first : step cmpOut s = a := by
    rw [show cmpOut = _ from rfl, memCmp s .rsi 8 (.imm 32) 5 h.running (by decide),
      readImmQ, h.pc]
    rfl
  have second : step cmpIn b = c := by
    rw [show cmpIn = _ from rfl, memCmp b .rsi 0 (.imm 192) 7 h.running (by decide), readImmQ]
    have zero : s.regs.rsi + (0 : Address) = s.regs.rsi := BitVec.add_zero _
    simp [c, b, a, inSize, Cpu.setRip, Cpu.setFlags, Regs.get, zero, BitVec.add_assoc]
  have endOut : Cc.eval .b a.flags = false := by
    rw [show a.flags = Flags.sub .q outSize 32 s.flags from rfl, cmpBelow]
    exact decide_eq_false outBound
  have endIn : Cc.eval .b c.flags = false := by
    rw [show c.flags = Flags.sub .q inSize 192 b.flags from rfl, cmpBelow]
    exact decide_eq_false inBound
  have path1 := branchPair 0 11 356 cmpOut .b 345 6 h.code start h.running
    (show a.ms = none from h.running) (show a.mem = s.mem from rfl) (show a.rip = _ from rfl)
    first (by decide) (by decide) (h.canonicalCode 356 (by decide)) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide)
  rw [endOut] at path1
  have pair1 : BeforeReturn base s _ b := path1
  have path2 := branchPair 11 24 362 cmpIn .b 338 6 (show memoryImage base b.mem = _ from h.code)
    (show b.rip = _ from rfl) (show b.ms = none from h.running) (show c.ms = none from h.running)
    (show c.mem = b.mem from rfl) (show c.rip = _ from rfl) second
    (by decide) (by decide) (h.canonicalCode 362 (by decide)) (by decide)
    (by decide +kernel) (by decide +kernel) (by decide)
  rw [endIn] at path2
  have pair2 : BeforeReturn base b _ d := path2
  have path3 : BeforeReturn base d [observe d move] t :=
    BeforeReturn.atOffset 24 h.code h.running rfl (by decide) (by decide +kernel) (by decide)
      (by rw [show move = _ from rfl, regMove d .rsi .rdx 3 h.running]; simp [t, d, c, b, a, Cpu.setRip, Cpu.setFlags, Regs.get, BitVec.add_assoc])
  refine ⟨_, t, pair1.join (pair2.join path3), rfl, rfl, rfl, h.running, ?_, ?_⟩
  · simp [t, d, c, b, a, Cpu.setReg, Cpu.setRip, Cpu.setFlags, Value.writeView]
  · simp [t, d, c, b, a, Cpu.setReg, Cpu.setRip, Cpu.setFlags, ambient, Flags.sub,
      Flags.fromResult]

end Quic.Layout.X86_64
