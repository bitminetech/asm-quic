import Proofs.QuicDetectLossARM64Prologue

namespace Quic.DetectLoss.ARM64

open Arm64
open Expected (MachineEvent Word)

set_option maxRecDepth 6000
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

private abbrev addr := instructionAddress

private theorem restore (base : Word) (s : State) (low high : BitVec 5) (offset : Word)
    (aligned : s.spAligned = true)
    (readLow : s.mem.canRead (s.sp + offset) 8 = true)
    (readHigh : s.mem.canRead (s.sp + offset + 8) 8 = true) :
    (program base).evalInst (.ldp .W64 false (.gpr low) (.gpr high) (.Offset .sp offset)) s =
      (set (set s low (s.mem.read64 (s.sp + offset))) high
        (s.mem.read64 (s.sp + offset + 8))).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  change (if !(s.mem.canRead (s.sp + offset) 8 && s.mem.canRead (s.sp + offset + 8) 8) then _ else _) = _
  rw [readLow, readHigh]
  rfl

private theorem restoreLast (base : Word) (s : State)
    (aligned : s.spAligned = true)
    (readLow : s.mem.canRead s.sp 8 = true)
    (readHigh : s.mem.canRead (s.sp + 8) 8 = true) :
    (program base).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 176)) s =
      ((set (set s 29 (s.mem.read64 s.sp)) 30 (s.mem.read64 (s.sp + 8))).writeReg64 .sp
        (s.sp + 176)).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  simp only [Bool.not_true, Bool.false_eq_true, if_false]
  change (if !(s.mem.canRead s.sp 8 && s.mem.canRead (s.sp + 8) 8) then _ else _) = _
  rw [readLow, readHigh]
  rfl

/-- The linked ARM64 epilogue restores the saved registers and returns to
the saved link, with no memory writes and the full 176-byte deallocation. -/
theorem detector_epilogue (base : Word) (s : State)
    (image : HasImage base s.mem) (running : s.status = .Running)
    (pc : s.pc = addr base 144) (aligned : s.spAligned = true)
    (readable : ∀ offset : Nat, offset % 8 = 0 → offset + 8 ≤ 96 →
      s.mem.canRead (s.sp + BitVec.ofNat 64 offset) 8 = true) :
    ∃ t, Fetched (program base) s
      [.fetch (addr base 144) 4, .read (s.sp + 80) 16,
        .fetch (addr base 145) 4, .read (s.sp + 64) 16,
        .fetch (addr base 146) 4, .read (s.sp + 48) 16,
        .fetch (addr base 147) 4, .read (s.sp + 32) 16,
        .fetch (addr base 148) 4, .read (s.sp + 16) 16,
        .fetch (addr base 149) 4, .read s.sp 16,
        .fetch (addr base 150) 4] t ∧
      t.pc = s.mem.read64 (s.sp + 8) ∧ t.sp = s.sp + 176 ∧ t.mem = s.mem ∧
      t.status = .Running ∧ value t 29#5 = s.mem.read64 s.sp ∧
      value t 30#5 = s.mem.read64 (s.sp + 8) ∧
      (∀ reg : BitVec 5, 19 ≤ reg.toNat → reg.toNat ≤ 28 →
        value t reg = s.mem.read64 (s.sp + BitVec.ofNat 64 (16 + 8 * (reg.toNat - 19)))) ∧
      ∀ reg : BitVec 5, reg.toNat < 19 → value t reg = value s reg := by
  let pair0 := Instr.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)
  let a := (set (set s 27 (s.mem.read64 (s.sp + 80))) 28 (s.mem.read64 (s.sp + 88))).setPC
    (addr base 145)
  have e0 : (program base).evalInst pair0 s = a := by
    have low : s.mem.canRead (s.sp + 80) 8 = true := readable 80 (by decide) (by decide)
    have high : s.mem.canRead (s.sp + 88) 8 = true := readable 88 (by decide) (by decide)
    have plus : s.sp + 80 + 8 = s.sp + 88 := by bv_omega
    rw [show (program base).evalInst pair0 s = _ from restore base s 27 28 80
      (show s.spAligned = true from aligned) low (by rwa [plus])]
    simp [a, State.advancePC, State.setPC, set, State.writeReg64,
      pc,
      show s.mem = s.mem from rfl, show s.sp = s.sp from rfl, addr, instructionAddress,
      BitVec.add_assoc]
  let pair1 := Instr.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)
  let b := (set (set a 25 (s.mem.read64 (s.sp + 64))) 26 (s.mem.read64 (s.sp + 72))).setPC
    (addr base 146)
  have e1 : (program base).evalInst pair1 a = b := by
    have low : a.mem.canRead (a.sp + 64) 8 = true := readable 64 (by decide) (by decide)
    have high : a.mem.canRead (a.sp + 72) 8 = true := readable 72 (by decide) (by decide)
    have plus : a.sp + 64 + 8 = a.sp + 72 := by bv_omega
    rw [show (program base).evalInst pair1 a = _ from restore base a 25 26 64
      (show a.spAligned = true from aligned) low (by rwa [plus])]
    simp [b, State.advancePC, State.setPC, set, State.writeReg64,
      show a.pc = addr base 145 from rfl,
      show a.mem = s.mem from rfl, show a.sp = s.sp from rfl, addr, instructionAddress,
      BitVec.add_assoc]
  let pair2 := Instr.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)
  let c := (set (set b 23 (s.mem.read64 (s.sp + 48))) 24 (s.mem.read64 (s.sp + 56))).setPC
    (addr base 147)
  have e2 : (program base).evalInst pair2 b = c := by
    have low : b.mem.canRead (b.sp + 48) 8 = true := readable 48 (by decide) (by decide)
    have high : b.mem.canRead (b.sp + 56) 8 = true := readable 56 (by decide) (by decide)
    have plus : b.sp + 48 + 8 = b.sp + 56 := by bv_omega
    rw [show (program base).evalInst pair2 b = _ from restore base b 23 24 48
      (show b.spAligned = true from aligned) low (by rwa [plus])]
    simp [c, State.advancePC, State.setPC, set, State.writeReg64,
      show b.pc = addr base 146 from rfl,
      show b.mem = s.mem from rfl, show b.sp = s.sp from rfl, addr, instructionAddress,
      BitVec.add_assoc]
  let pair3 := Instr.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)
  let d := (set (set c 21 (s.mem.read64 (s.sp + 32))) 22 (s.mem.read64 (s.sp + 40))).setPC
    (addr base 148)
  have e3 : (program base).evalInst pair3 c = d := by
    have low : c.mem.canRead (c.sp + 32) 8 = true := readable 32 (by decide) (by decide)
    have high : c.mem.canRead (c.sp + 40) 8 = true := readable 40 (by decide) (by decide)
    have plus : c.sp + 32 + 8 = c.sp + 40 := by bv_omega
    rw [show (program base).evalInst pair3 c = _ from restore base c 21 22 32
      (show c.spAligned = true from aligned) low (by rwa [plus])]
    simp [d, State.advancePC, State.setPC, set, State.writeReg64,
      show c.pc = addr base 147 from rfl,
      show c.mem = s.mem from rfl, show c.sp = s.sp from rfl, addr, instructionAddress,
      BitVec.add_assoc]
  let pair4 := Instr.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)
  let e := (set (set d 19 (s.mem.read64 (s.sp + 16))) 20 (s.mem.read64 (s.sp + 24))).setPC
    (addr base 149)
  have e4 : (program base).evalInst pair4 d = e := by
    have low : d.mem.canRead (d.sp + 16) 8 = true := readable 16 (by decide) (by decide)
    have high : d.mem.canRead (d.sp + 24) 8 = true := readable 24 (by decide) (by decide)
    have plus : d.sp + 16 + 8 = d.sp + 24 := by bv_omega
    rw [show (program base).evalInst pair4 d = _ from restore base d 19 20 16
      (show d.spAligned = true from aligned) low (by rwa [plus])]
    simp [e, State.advancePC, State.setPC, set, State.writeReg64,
      show d.pc = addr base 148 from rfl,
      show d.mem = s.mem from rfl, show d.sp = s.sp from rfl, addr, instructionAddress,
      BitVec.add_assoc]
  let last := Instr.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 176)
  let f := ((set (set e 29 (s.mem.read64 s.sp)) 30 (s.mem.read64 (s.sp + 8))).writeReg64 .sp
    (s.sp + 176)).setPC (addr base 150)
  let ret := Instr.ret .lr
  let t := f.setPC (s.mem.read64 (s.sp + 8))
  have e5 : (program base).evalInst last e = f := by
    rw [show (program base).evalInst last e = _ from restoreLast base e aligned
      (show e.mem.canRead e.sp 8 = true by simpa using readable 0 (by decide) (by decide))
      (readable 8 (by decide) (by decide))]
    simp [f, State.advancePC, State.setPC, set, State.writeReg64,
      show e.pc = addr base 149 from rfl, show e.mem = s.mem from rfl,
      show e.sp = s.sp from rfl, addr, instructionAddress, BitVec.add_assoc]
  have linkWord : value f 30#5 = s.mem.read64 (s.sp + 8) := by
    simp [f, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
  have e6 : (program base).evalInst ret f = t := by
    change f.setPC (value f 30#5) = t
    rw [linkWord]
  have run6 := stepAt base f t t ⟨150, by decide⟩ ret image running rfl (by decide +kernel) e6 (.done t)
  have run5 := stepAt base e f t ⟨149, by decide⟩ last image running rfl (by decide +kernel) e5 run6
  have run4 := stepAt base d e t ⟨148, by decide⟩ pair4 image running rfl
    (by decide +kernel) e4 run5
  have run3 := stepAt base c d t ⟨147, by decide⟩ pair3 image running rfl
    (by decide +kernel) e3 run4
  have run2 := stepAt base b c t ⟨146, by decide⟩ pair2 image running rfl
    (by decide +kernel) e2 run3
  have run1 := stepAt base a b t ⟨145, by decide⟩ pair1 image running rfl
    (by decide +kernel) e1 run2
  have run0 := stepAt base s a t ⟨144, by decide⟩ pair0 image running pc
    (by decide +kernel) e0 run1
  refine ⟨t, ?_, rfl, rfl, rfl, running, ?_, linkWord, ?_, ?_⟩
  · simpa only [observe, pair0, pair1, pair2, pair3, pair4, last, ret, pc,
      show a.pc = addr base 145 from rfl, show b.pc = addr base 146 from rfl,
      show c.pc = addr base 147 from rfl, show d.pc = addr base 148 from rfl,
      show e.pc = addr base 149 from rfl, show f.pc = addr base 150 from rfl,
      show s.readReg64 .sp = s.sp from rfl, show a.readReg64 .sp = s.sp from rfl,
      show b.readReg64 .sp = s.sp from rfl, show c.readReg64 .sp = s.sp from rfl,
      show d.readReg64 .sp = s.sp from rfl, show e.readReg64 .sp = s.sp from rfl] using run0
  · simp [f, t, set, value, State.setPC, State.writeReg64, State.readReg64, RegFile.write, RegFile.read]
  · intro reg lo hi
    have choices : reg = 19#5 ∨ reg = 20#5 ∨ reg = 21#5 ∨ reg = 22#5 ∨ reg = 23#5 ∨
        reg = 24#5 ∨ reg = 25#5 ∨ reg = 26#5 ∨ reg = 27#5 ∨ reg = 28#5 := by
      have casesNat : ∀ n : Nat, 19 ≤ n → n ≤ 28 → n = 19 ∨ n = 20 ∨ n = 21 ∨ n = 22 ∨
          n = 23 ∨ n = 24 ∨ n = 25 ∨ n = 26 ∨ n = 27 ∨ n = 28 := by
        intro n hn hm
        omega
      have convert (n : Nat) (h : n < 32) (eq : reg.toNat = n) : reg = BitVec.ofNat 5 n := by
        apply BitVec.eq_of_toNat_eq
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt h]
        exact eq
      rcases casesNat reg.toNat lo hi with h | h | h | h | h | h | h | h | h | h
      · exact Or.inl (convert 19 (by decide) h)
      · exact Or.inr (Or.inl (convert 20 (by decide) h))
      · exact Or.inr (Or.inr (Or.inl (convert 21 (by decide) h)))
      · exact Or.inr (Or.inr (Or.inr (Or.inl (convert 22 (by decide) h))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (convert 23 (by decide) h)))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (convert 24 (by decide) h))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (convert 25 (by decide) h)))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (convert 26 (by decide) h))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (convert 27 (by decide) h)))))))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (convert 28 (by decide) h)))))))))
    rcases choices with he | he | he | he | he | he | he | he | he | he <;>
      subst reg <;>
      simp [a, b, c, d, e, f, t, set, value, State.setPC, State.writeReg64,
        State.readReg64, RegFile.write, RegFile.read]
  · intro reg lo
    have diff (n : Nat) (loN : 19 ≤ n) (hi : n < 32) : reg ≠ BitVec.ofNat 5 n := by
      intro eq
      rw [eq, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hi] at lo
      omega
    simp [a, b, c, d, e, f, t, set, value, State.setPC, State.writeReg64,
      State.readReg64, RegFile.write, RegFile.read,
      diff 19 (by decide) (by decide), diff 20 (by decide) (by decide),
      diff 21 (by decide) (by decide), diff 22 (by decide) (by decide),
      diff 23 (by decide) (by decide), diff 24 (by decide) (by decide),
      diff 25 (by decide) (by decide), diff 26 (by decide) (by decide),
      diff 27 (by decide) (by decide), diff 28 (by decide) (by decide),
      diff 29 (by decide) (by decide), diff 30 (by decide) (by decide)]

end Quic.DetectLoss.ARM64
