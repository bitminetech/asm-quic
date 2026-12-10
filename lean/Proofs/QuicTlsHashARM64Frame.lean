import Models.QuicTlsHashARM64
/-! Pair load/store lemmas adapted from asm-discv5 Discv5BucketARM64Execute. -/
namespace Quic.TlsHash.ARM64
open Arm64

def loadPair (s : State) (addr : BitVec 64) (a b : Reg) : State :=
  (s.writeReg64 a (s.mem.read64 addr)).writeReg64 b (s.mem.read64 (addr + 8))

theorem load_offset (base : BitVec 64) (s : State) (off : BitVec 64) (a b : Reg)
    (aligned : s.spAligned = true) (left : s.mem.canRead (s.sp + off) 8 = true)
    (right : s.mem.canRead (s.sp + off + 8) 8 = true) :
    (program base).evalInst (.ldp .W64 false a b (.Offset .sp off)) s =
      (loadPair s (s.sp + off) a b).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canRead (s.sp + off) 8 && s.mem.canRead (s.sp + off + 8) 8) then _ else _) = _
  rw [left, right]
  rfl

theorem load_last (base : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (left : s.mem.canRead s.sp 8 = true) (right : s.mem.canRead (s.sp + 8) 8 = true) :
    (program base).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)) s =
      (loadPair (s.writeReg64 .sp (s.sp + 96)) s.sp (.gpr 29) .lr).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canRead s.sp 8 && s.mem.canRead (s.sp + 8) 8) then _ else _) = _
  rw [left, right]
  rfl

theorem restore_decode :
  decode words[10]! = some (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) ∧
  decode words[11]! = some (.ldp .W64 false (.gpr 25) (.gpr 26) (.Offset .sp 64)) ∧
  decode words[12]! = some (.ldp .W64 false (.gpr 23) (.gpr 24) (.Offset .sp 48)) ∧
  decode words[13]! = some (.ldp .W64 false (.gpr 21) (.gpr 22) (.Offset .sp 32)) ∧
  decode words[14]! = some (.ldp .W64 false (.gpr 19) (.gpr 20) (.Offset .sp 16)) ∧
  decode words[15]! = some (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)) ∧
  decode words[16]! = some (.ret .lr) := by decide +kernel

theorem return_instruction (base : BitVec 64) (s : State) :
    (program base).evalInst (.ret .lr) s = s.setPC (s.readReg64 .lr) := by rfl

def savePair (s : State) (addr : BitVec 64) (a b : Reg) : State :=
  s.setMem ((s.mem.write64 addr (s.readReg64 a)).write64 (addr + 8) (s.readReg64 b))

theorem save_first (base : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (left : s.mem.canWrite (s.sp - 96#64) 8 = true)
    (right : s.mem.canWrite (s.sp - 96#64 + 8) 8 = true) :
    (program base).evalInst (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96))) s =
      ((savePair s (s.sp - 96#64) (.gpr 29) .lr).writeReg64 .sp (s.sp - 96#64)).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canWrite (s.sp + (-96#64)) 8 && s.mem.canWrite (s.sp + (-96#64) + 8) 8) then _ else _) = _
  rw [← BitVec.sub_eq_add_neg, left, right]
  change ((savePair s (s.sp + (-96#64)) (.gpr 29) .lr).writeReg64 .sp (s.sp + (-96#64))).advancePC = _
  rw [← BitVec.sub_eq_add_neg]

theorem save_offset (base : BitVec 64) (s : State) (off : BitVec 64) (a b : Reg)
    (aligned : s.spAligned = true) (left : s.mem.canWrite (s.sp + off) 8 = true)
    (right : s.mem.canWrite (s.sp + off + 8) 8 = true) :
    (program base).evalInst (.stp .W64 a b (.Offset .sp off)) s =
      (savePair s (s.sp + off) a b).advancePC := by
  change (if !s.spAligned then _ else _) = _
  rw [aligned]
  change (if !(s.mem.canWrite (s.sp + off) 8 && s.mem.canWrite (s.sp + off + 8) 8) then _ else _) = _
  rw [left, right]
  rfl

theorem save_decode :
  decode words[0]! = some (.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-96))) ∧
  decode words[1]! = some (.addSubImm .W64 .ADD (.gpr 29) .sp 0 false) ∧
  decode words[2]! = some (.stp .W64 (.gpr 19) (.gpr 20) (.Offset .sp 16)) ∧
  decode words[3]! = some (.stp .W64 (.gpr 21) (.gpr 22) (.Offset .sp 32)) ∧
  decode words[4]! = some (.stp .W64 (.gpr 23) (.gpr 24) (.Offset .sp 48)) ∧
  decode words[5]! = some (.stp .W64 (.gpr 25) (.gpr 26) (.Offset .sp 64)) ∧
  decode words[6]! = some (.stp .W64 (.gpr 27) (.gpr 28) (.Offset .sp 80)) := by decide +kernel

theorem restore27_keeps (base : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (left : s.mem.canRead (s.sp + 80) 8 = true)
    (right : s.mem.canRead (s.sp + 80 + 8) 8 = true) :
    let t := (program base).evalInst (.ldp .W64 false (.gpr 27) (.gpr 28) (.Offset .sp 80)) s
    t.readReg64 .x0 = s.readReg64 .x0 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      t.readReg64 (.gpr 27) = s.mem.read64 (s.sp + 80) ∧
      t.readReg64 (.gpr 28) = s.mem.read64 (s.sp + 80 + 8) := by
  rw [load_offset base s 80 (.gpr 27) (.gpr 28) aligned left right]
  simp [loadPair, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]

theorem saved_pair_keeps (base : BitVec 64) (s : State) (off : BitVec 64) (a b : Reg)
    (pair : savedPair a b) (aligned : s.spAligned = true)
    (left : s.mem.canRead (s.sp + off) 8 = true)
    (right : s.mem.canRead (s.sp + off + 8) 8 = true) :
    let t := (program base).evalInst (.ldp .W64 false a b (.Offset .sp off)) s
    t.readReg64 .x0 = s.readReg64 .x0 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
    t.status = s.status ∧ t.pc = s.pc + 4 ∧ t.readReg64 a = s.mem.read64 (s.sp + off) ∧
    t.readReg64 b = s.mem.read64 (s.sp + off + 8) := by
  rw [load_offset base s off a b aligned left right]
  rcases pair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
    simp [loadPair, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]

theorem last_pair_keeps (base : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (left : s.mem.canRead s.sp 8 = true) (right : s.mem.canRead (s.sp + 8) 8 = true) :
    let t := (program base).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)) s
    t.readReg64 .x0 = s.readReg64 .x0 ∧ t.mem = s.mem ∧ t.sp = s.sp + 96 ∧
    t.status = s.status ∧ t.pc = s.pc + 4 ∧ t.readReg64 (.gpr 29) = s.mem.read64 s.sp ∧ t.readReg64 .lr = s.mem.read64 (s.sp + 8) := by
  rw [load_last base s aligned left right]
  simp [loadPair, State.advancePC, State.readReg64, State.writeReg64, RegFile.read, RegFile.write]

theorem restore_step_summary (base : BitVec 64) (s : State) (off : BitVec 64) (a b : Reg)
    (pair : savedPair a b) (aligned : s.spAligned = true)
    (left : s.mem.canRead (s.sp + off) 8 = true)
    (right : s.mem.canRead (s.sp + off + 8) 8 = true) :
    let t := restoreOne base s off a b
    t.readReg64 .x0 = s.readReg64 .x0 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      t.status = s.status ∧ t.pc = s.pc + 4 := by
  exact (saved_pair_keeps base s off a b pair aligned left right).imp_right (fun x => ⟨x.1, x.2.1, x.2.2.1, x.2.2.2.1⟩)

theorem five_restore (base : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (grants : ∀ n : Nat, n < 12 → s.mem.canRead (s.sp + BitVec.ofNat 64 (8*n)) 8 = true) :
    let t := restoreFive base s
    t.readReg64 .x0 = s.readReg64 .x0 ∧ t.mem = s.mem ∧ t.sp = s.sp ∧
      t.status = s.status ∧ t.pc = s.pc + 20 := by
  let s1 := restoreOne base s 80 (.gpr 27) (.gpr 28)
  have l1 : s.mem.canRead (s.sp + 80) 8 = true := by simpa [BitVec.add_assoc] using grants 10 (by decide)
  have r1 : s.mem.canRead (s.sp + 80 + 8) 8 = true := by simpa [BitVec.add_assoc] using grants 11 (by decide)
  have h1 := restore_step_summary base s 80 (.gpr 27) (.gpr 28) (by simp [savedPair]) aligned l1 r1
  change s1.readReg64 .x0 = s.readReg64 .x0 ∧ s1.mem = s.mem ∧ s1.sp = s.sp ∧ s1.status = s.status ∧ s1.pc = s.pc + 4 at h1
  obtain ⟨x1, m1, sp1, st1, pc1⟩ := h1
  let s2 := restoreOne base s1 64 (.gpr 25) (.gpr 26)
  have a2 : s1.spAligned = true := by simpa [State.spAligned, sp1] using aligned
  have l2 : s1.mem.canRead (s1.sp + 64) 8 = true := by simpa [BitVec.add_assoc, m1, sp1] using grants 8 (by decide)
  have r2 : s1.mem.canRead (s1.sp + 64 + 8) 8 = true := by simpa [BitVec.add_assoc, m1, sp1] using grants 9 (by decide)
  have h2 := restore_step_summary base s1 64 (.gpr 25) (.gpr 26) (by simp [savedPair]) a2 l2 r2
  change s2.readReg64 .x0 = s1.readReg64 .x0 ∧ s2.mem = s1.mem ∧ s2.sp = s1.sp ∧ s2.status = s1.status ∧ s2.pc = s1.pc + 4 at h2
  obtain ⟨x2, m2, sp2, st2, pc2⟩ := h2
  have m2 : s2.mem = s.mem := m2.trans m1
  have sp2 : s2.sp = s.sp := sp2.trans sp1
  have st2 : s2.status = s.status := st2.trans st1
  have x2 : s2.readReg64 .x0 = s.readReg64 .x0 := x2.trans x1
  let s3 := restoreOne base s2 48 (.gpr 23) (.gpr 24)
  have a3 : s2.spAligned = true := by simpa [State.spAligned, sp2] using aligned
  have l3 : s2.mem.canRead (s2.sp + 48) 8 = true := by simpa [BitVec.add_assoc, m2, sp2] using grants 6 (by decide)
  have r3 : s2.mem.canRead (s2.sp + 48 + 8) 8 = true := by simpa [BitVec.add_assoc, m2, sp2] using grants 7 (by decide)
  have h3 := restore_step_summary base s2 48 (.gpr 23) (.gpr 24) (by simp [savedPair]) a3 l3 r3
  change s3.readReg64 .x0 = s2.readReg64 .x0 ∧ s3.mem = s2.mem ∧ s3.sp = s2.sp ∧ s3.status = s2.status ∧ s3.pc = s2.pc + 4 at h3
  obtain ⟨x3, m3, sp3, st3, pc3⟩ := h3
  have m3 : s3.mem = s.mem := m3.trans m2
  have sp3 : s3.sp = s.sp := sp3.trans sp2
  have st3 : s3.status = s.status := st3.trans st2
  have x3 : s3.readReg64 .x0 = s.readReg64 .x0 := x3.trans x2
  let s4 := restoreOne base s3 32 (.gpr 21) (.gpr 22)
  have a4 : s3.spAligned = true := by simpa [State.spAligned, sp3] using aligned
  have l4 : s3.mem.canRead (s3.sp + 32) 8 = true := by simpa [BitVec.add_assoc, m3, sp3] using grants 4 (by decide)
  have r4 : s3.mem.canRead (s3.sp + 32 + 8) 8 = true := by simpa [BitVec.add_assoc, m3, sp3] using grants 5 (by decide)
  have h4 := restore_step_summary base s3 32 (.gpr 21) (.gpr 22) (by simp [savedPair]) a4 l4 r4
  change s4.readReg64 .x0 = s3.readReg64 .x0 ∧ s4.mem = s3.mem ∧ s4.sp = s3.sp ∧ s4.status = s3.status ∧ s4.pc = s3.pc + 4 at h4
  obtain ⟨x4, m4, sp4, st4, pc4⟩ := h4
  have m4 : s4.mem = s.mem := m4.trans m3
  have sp4 : s4.sp = s.sp := sp4.trans sp3
  have st4 : s4.status = s.status := st4.trans st3
  have x4 : s4.readReg64 .x0 = s.readReg64 .x0 := x4.trans x3
  let s5 := restoreOne base s4 16 (.gpr 19) (.gpr 20)
  have a5 : s4.spAligned = true := by simpa [State.spAligned, sp4] using aligned
  have l5 : s4.mem.canRead (s4.sp + 16) 8 = true := by simpa [BitVec.add_assoc, m4, sp4] using grants 2 (by decide)
  have r5 : s4.mem.canRead (s4.sp + 16 + 8) 8 = true := by simpa [BitVec.add_assoc, m4, sp4] using grants 3 (by decide)
  have h5 := restore_step_summary base s4 16 (.gpr 19) (.gpr 20) (by simp [savedPair]) a5 l5 r5
  change s5.readReg64 .x0 = s4.readReg64 .x0 ∧ s5.mem = s4.mem ∧ s5.sp = s4.sp ∧ s5.status = s4.status ∧ s5.pc = s4.pc + 4 at h5
  obtain ⟨x5, m5, sp5, st5, pc5⟩ := h5
  have m5 : s5.mem = s.mem := m5.trans m4
  have sp5 : s5.sp = s.sp := sp5.trans sp4
  have st5 : s5.status = s.status := st5.trans st4
  have x5 : s5.readReg64 .x0 = s.readReg64 .x0 := x5.trans x4
  change s5.readReg64 .x0 = _ ∧ s5.mem = _ ∧ s5.sp = _ ∧ s5.status = _ ∧ s5.pc = _
  refine ⟨x5, m5, sp5, st5, ?_⟩
  rw [pc5, pc4, pc3, pc2, pc1]
  simp [BitVec.add_assoc]

theorem full_restore (base : BitVec 64) (s : State) (aligned : s.spAligned = true)
    (grants : ∀ n : Nat, n < 12 → s.mem.canRead (s.sp + BitVec.ofNat 64 (8*n)) 8 = true) :
    let t := restoreFull base s
    t.readReg64 .x0 = s.readReg64 .x0 ∧ t.mem = s.mem ∧ t.sp = s.sp + 96 ∧
    t.status = s.status ∧ t.pc = s.mem.read64 (s.sp + 8) := by
  let r := restoreFive base s
  have first := five_restore base s aligned grants
  change r.readReg64 .x0 = _ ∧ r.mem = _ ∧ r.sp = _ ∧ r.status = _ ∧ r.pc = _ at first
  obtain ⟨x, mem, sp, st, _⟩ := first
  have align : r.spAligned = true := by simpa [State.spAligned, sp] using aligned
  have left : r.mem.canRead r.sp 8 = true := by simpa [mem, sp] using grants 0 (by decide)
  have right : r.mem.canRead (r.sp + 8) 8 = true := by simpa [mem, sp] using grants 1 (by decide)
  let v := (program base).evalInst (.ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 96)) r
  have last := last_pair_keeps base r align left right
  change v.readReg64 .x0 = _ ∧ v.mem = _ ∧ v.sp = _ ∧ v.status = _ ∧ v.pc = _ ∧ _ at last
  obtain ⟨vx, vm, vs, vt, _, _, vl⟩ := last
  change let out := (program base).evalInst (.ret .lr) v
    out.readReg64 .x0 = s.readReg64 .x0 ∧ out.mem = s.mem ∧ out.sp = s.sp + 96 ∧
      out.status = s.status ∧ out.pc = s.mem.read64 (s.sp + 8)
  dsimp only
  rw [return_instruction]
  change v.readReg64 .x0 = s.readReg64 .x0 ∧ v.mem = s.mem ∧ v.sp = s.sp + 96 ∧
    v.status = s.status ∧ v.readReg64 .lr = s.mem.read64 (s.sp + 8)
  rw [sp] at vs
  change v.readReg64 .lr = r.mem.read64 (r.sp + 8) at vl
  rw [mem, sp] at vl
  exact ⟨vx.trans x, vm.trans mem, vs, vt.trans st, vl⟩
end Quic.TlsHash.ARM64
