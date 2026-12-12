import Proofs.QuicHeapAllocARM64Select

namespace Quic.HeapAlloc.ARM64
open Arm64 Registered Quic.Baseline

attribute [local irreducible] Memory.write32 Memory.write64

private theorem reg_advance (s : State) (r : BitVec 5) : reg s.advancePC r = reg s r := rfl
private theorem reg_pc (s : State) (pc : Word) (r : BitVec 5) : reg (s.setPC pc) r = reg s r := rfl
private theorem reg_mem (s : State) (m : Memory) (r : BitVec 5) : reg (s.setMem m) r = reg s r := rfl
private theorem reg_flag (s : State) (f : PState) (r : BitVec 5) : reg (s.setPState f) r = reg s r := rfl

private theorem mem_advance (s : State) : s.advancePC.mem = s.mem := rfl
private theorem mem_set (s : State) (m : Memory) : (s.setMem m).mem = m := rfl
private theorem mem_reg (s : State) (r : BitVec 5) (v : Word) : (putReg s r v).mem = s.mem := rfl

def splitOrder (s : State) : Word := reg s 9 - 1
def splitSize (s : State) : Word := reg s 10 >>> (1 : Nat)
def splitOffset (s : State) : Word := reg s 14 + splitSize s
def splitBlock (s : State) : Word := reg s 8 + splitOffset s
def splitHead (s : State) : Word := reg s 12 + (splitOrder s <<< 3)

def splitTrace (p : Buffers) (s : State) : List Event :=
  [plain p.entry 33, plain p.entry 34, plain p.entry 35, plain p.entry 36,
   plain p.entry 37, plain p.entry 38,
   ⟨pcAt p.entry 39, 4, some (.write, splitBlock s, 4)⟩, plain p.entry 40,
   ⟨pcAt p.entry 41, 4, some (.write, splitBlock s + 4, 4)⟩,
   ⟨pcAt p.entry 42, 4, some (.write, splitBlock s + 8, 8)⟩,
   ⟨pcAt p.entry 43, 4, some (.write, splitBlock s + 16, 8)⟩,
   ⟨pcAt p.entry 44, 4, some (.write, splitHead s, 8)⟩, plain p.entry 45]

def splitMemory (s : State) : Memory :=
  let m := s.mem.write32 (splitBlock s) ((splitOrder s).setWidth 32)
  let m := m.write32 (splitBlock s + 4) 1
  let m := m.write64 (splitBlock s + 8) (reg s 13)
  let m := m.write64 (splitBlock s + 16) (reg s 13)
  m.write64 (splitHead s) (splitOffset s)

private theorem next_site {base : Word} {i : Nat} {s : State} (pc : s.pc = pcAt base i) :
    s.advancePC.pc = pcAt base (i+1) := by
  change s.pc + 4#64 = _
  rw [pc]
  exact pc_plus base i 1

theorem split_exit {p : Buffers} {s : State}
    (img : HasImage p.entry s.mem) (live : s.status = .Running)
    (pc : s.pc = pcAt p.entry 33) (done : reg s 9 = reg s 11) :
    Steps p.entry [plain p.entry 33, plain p.entry 34] s
      ((s.setPState (compareFlags (reg s 9) (reg s 11))).setPC (pcAt p.entry 46)) := by
  let a := (s.setPState (compareFlags (reg s 9) (reg s 11))).advancePC
  have aPC : a.pc = pcAt p.entry 34 := next_site pc
  have branch : run p.entry 34 a = a.setPC (pcAt p.entry 46) := by
    rw [effect34, branchEQ _ (reg s 9) (reg s 11) _ rfl, if_pos done, aPC]
    exact congrArg a.setPC (pc_plus p.entry 34 12)
  exact steps_append (one ⟨33, by decide⟩ img live pc (effect33 _ _))
    (one (s := a) ⟨34, by decide⟩ img live aPC branch)

set_option maxHeartbeats 5000000 in
theorem split_once {p : Buffers} {s : State}
    (img : HasImage p.entry s.mem) (live : s.status = .Running)
    (pc : s.pc = pcAt p.entry 33) (more : reg s 9 ≠ reg s 11)
    (w39 : s.mem.canWrite (splitBlock s) 4 = true)
    (w41 : s.mem.canWrite (splitBlock s + 4) 4 = true)
    (w42 : s.mem.canWrite (splitBlock s + 8) 8 = true)
    (w43 : s.mem.canWrite (splitBlock s + 16) 8 = true)
    (w44 : s.mem.canWrite (splitHead s) 8 = true)
    (a39 : CodeApart p.entry (splitBlock s) 4)
    (a41 : CodeApart p.entry (splitBlock s + 4) 4)
    (a42 : CodeApart p.entry (splitBlock s + 8) 8)
    (a43 : CodeApart p.entry (splitBlock s + 16) 8)
    (a44 : CodeApart p.entry (splitHead s) 8) :
    ∃ t, Steps p.entry (splitTrace p s) s t ∧ t.pc = pcAt p.entry 33 ∧
      t.mem = splitMemory s ∧ HasImage p.entry t.mem ∧
      t.status = s.status ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧
      reg t 9 = splitOrder s ∧ reg t 10 = splitSize s ∧
      (∀ r : BitVec 5, r ≠ 9 → r ≠ 10 → r ≠ 15 → r ≠ 16 → r ≠ 17 →
        reg t r = reg s r) ∧ t.regs.read 31 = s.regs.read 31 := by
  let z33 := s
  let z34 := (z33.setPState (compareFlags (reg s 9) (reg s 11))).advancePC
  let z35 := z34.advancePC
  let z36 := (putReg z35 9 (splitOrder s)).advancePC
  let z37 := (putReg z36 10 (splitSize s)).advancePC
  let z38 := (putReg z37 15 (splitOffset s)).advancePC
  let z39 := (putReg z38 16 (splitBlock s)).advancePC
  let z40 := (z39.setMem (z39.mem.write32 (splitBlock s) ((splitOrder s).setWidth 32))).advancePC
  let z41 := (putReg z40 17 1).advancePC
  let z42 := (z41.setMem (z41.mem.write32 (splitBlock s + 4) 1)).advancePC
  let z43 := (z42.setMem (z42.mem.write64 (splitBlock s + 8) (reg s 13))).advancePC
  let z44 := (z43.setMem (z43.mem.write64 (splitBlock s + 16) (reg s 13))).advancePC
  let z45 := (z44.setMem (z44.mem.write64 (splitHead s) (splitOffset s))).advancePC
  let z46 := z45.setPC (pcAt p.entry 33)
  have pc33 : z33.pc = pcAt p.entry 33 := pc
  have pc34 : z34.pc = pcAt p.entry 34 := next_site pc33
  have pc35 : z35.pc = pcAt p.entry 35 := next_site pc34
  have pc36 : z36.pc = pcAt p.entry 36 := next_site pc35
  have pc37 : z37.pc = pcAt p.entry 37 := next_site pc36
  have pc38 : z38.pc = pcAt p.entry 38 := next_site pc37
  have pc39 : z39.pc = pcAt p.entry 39 := next_site pc38
  have pc40 : z40.pc = pcAt p.entry 40 := next_site pc39
  have pc41 : z41.pc = pcAt p.entry 41 := next_site pc40
  have pc42 : z42.pc = pcAt p.entry 42 := next_site pc41
  have pc43 : z43.pc = pcAt p.entry 43 := next_site pc42
  have pc44 : z44.pc = pcAt p.entry 44 := next_site pc43
  have pc45 : z45.pc = pcAt p.entry 45 := next_site pc44
  have eval33 : run p.entry 33 z33 = z34 := by
    exact effect33 p.entry s
  have run33 := one (s := z33) ⟨33, by decide⟩ img live pc33 eval33
  have eval34 : run p.entry 34 z34 = z35 := by
    rw [effect34, branchEQ _ (reg s 9) (reg s 11) _ rfl, if_neg more]
  have run34 := one (s := z34) ⟨34, by decide⟩ img live pc34 eval34
  have eval35 : run p.entry 35 z35 = z36 := by
    rw [effect35,
      show reg z35 9 = reg s 9 from rfl]
    rfl
  have run35 := one (s := z35) ⟨35, by decide⟩ img live pc35 eval35
  have eval36 : run p.entry 36 z36 = z37 := by
    rw [effect36,
      show reg z36 10 = reg s 10 from (putReg_other z35 9 10 (splitOrder s) (by decide))]
    rfl
  have run36 := one (s := z36) ⟨36, by decide⟩ img live pc36 eval36
  have eval37 : run p.entry 37 z37 = z38 := by
    rw [effect37,
      show reg z37 14 = reg s 14 from (putReg_other z36 10 14 (splitSize s) (by decide)).trans ((putReg_other z35 9 14 (splitOrder s) (by decide))),
      show reg z37 10 = (splitSize s) from (putReg_same z36 10 (splitSize s) (by decide))]
    rfl
  have run37 := one (s := z37) ⟨37, by decide⟩ img live pc37 eval37
  have eval38 : run p.entry 38 z38 = z39 := by
    rw [effect38,
      show reg z38 8 = reg s 8 from (putReg_other z37 15 8 (splitOffset s) (by decide)).trans ((putReg_other z36 10 8 (splitSize s) (by decide)).trans ((putReg_other z35 9 8 (splitOrder s) (by decide)))),
      show reg z38 15 = (splitOffset s) from (putReg_same z37 15 (splitOffset s) (by decide))]
    rfl
  have run38 := one (s := z38) ⟨38, by decide⟩ img live pc38 eval38

  have r39_16 : reg z39 16 = splitBlock s := by
    change reg (putReg z38 16 (splitBlock s)) 16 = _
    exact putReg_same z38 16 (splitBlock s) (by decide)
  have r39_9 : reg z39 9 = splitOrder s := by
    change reg (putReg (putReg (putReg (putReg z35 9 (splitOrder s)) 10 (splitSize s))
      15 (splitOffset s)) 16 (splitBlock s)) 9 = _
    rw [putReg_other _ _ _ _ (by decide), putReg_other _ _ _ _ (by decide),
      putReg_other _ _ _ _ (by decide), putReg_same _ _ _ (by decide)]
  have r41_16 : reg z41 16 = splitBlock s := by
    simp only [z41, z40, reg_advance, reg_mem, putReg_other _ _ _ _ (by decide : (16 : BitVec 5) ≠ 17)]
    exact r39_16
  have r41_17 : reg z41 17 = 1 := by
    simp only [z41, reg_advance, putReg_same _ _ _ (by decide : (17 : BitVec 5) ≠ 31)]
  have r41_other (r : BitVec 5) (o9 : r ≠ 9) (o10 : r ≠ 10) (o15 : r ≠ 15)
      (o16 : r ≠ 16) (o17 : r ≠ 17) : reg z41 r = reg s r := by
    simp only [z41, z40, z39, z38, z37, z36, z35, z34, z33, reg_advance, reg_mem, reg_flag,
      putReg_other _ _ _ _ o17, putReg_other _ _ _ _ o16, putReg_other _ _ _ _ o15,
      putReg_other _ _ _ _ o10, putReg_other _ _ _ _ o9]
  have r41_13 : reg z41 13 = reg s 13 :=
    r41_other 13 (by decide) (by decide) (by decide) (by decide) (by decide)
  have r41_12 : reg z41 12 = reg s 12 :=
    r41_other 12 (by decide) (by decide) (by decide) (by decide) (by decide)
  have r41_9 : reg z41 9 = splitOrder s := by
    simp only [z41, z40, reg_advance, reg_mem, putReg_other _ _ _ _ (by decide : (9 : BitVec 5) ≠ 17)]
    exact r39_9
  have r41_15 : reg z41 15 = splitOffset s := by
    simp only [z41, z40, z39, z38, reg_advance, reg_mem,
      putReg_other _ _ _ _ (by decide : (15 : BitVec 5) ≠ 17),
      putReg_other _ _ _ _ (by decide : (15 : BitVec 5) ≠ 16),
      putReg_same _ _ _ (by decide : (15 : BitVec 5) ≠ 31)]
  have store41 : z41.mem.canWrite (splitBlock s + 4) 4 = true := by
    simpa only [z41, z40, mem_advance, mem_reg, mem_set, writable_write32] using w41
  have store42 : z42.mem.canWrite (splitBlock s + 8) 8 = true := by
    simpa only [z42, z41, z40, mem_advance, mem_reg, mem_set, writable_write32] using w42
  have store43 : z43.mem.canWrite (splitBlock s + 16) 8 = true := by
    simpa only [z43, z42, z41, z40, mem_advance, mem_reg, mem_set, writable_write32,
      writable_write64] using w43
  have store44 : z44.mem.canWrite (splitHead s) 8 = true := by
    simpa only [z44, z43, z42, z41, z40, mem_advance, mem_reg, mem_set, writable_write32,
      writable_write64] using w44
  have r42 (i : BitVec 5) : reg z42 i = reg z41 i := by simp only [z42, reg_advance, reg_mem]
  have r43 (i : BitVec 5) : reg z43 i = reg z41 i := by simp only [z43, reg_advance, reg_mem, r42]
  have r44 (i : BitVec 5) : reg z44 i = reg z41 i := by simp only [z44, reg_advance, reg_mem, r43]
  have eval39 : run p.entry 39 z39 = z40 := by
    have dest : reg z39 16 = splitBlock s := r39_16
    have allowed : z39.mem.canWrite (reg z39 16) 4 = true := by
      rw [dest]
      exact w39
    rw [effect39 _ _ allowed, dest,
      show reg z39 9 = (splitOrder s) from r39_9]
  have run39 := one (s := z39) ⟨39, by decide⟩ img live pc39 eval39
  have image39 := image_write32 img a39 ((splitOrder s).setWidth 32)
  have eval40 : run p.entry 40 z40 = z41 := by
    rw [effect40]
  have run40 := one (s := z40) ⟨40, by decide⟩ image39 live pc40 eval40
  have eval41 : run p.entry 41 z41 = z42 := by
    have dest : (reg z41 16+4) = (splitBlock s + 4) := by
      rw [show reg z41 16 = (splitBlock s) from r41_16]
    have allowed : z41.mem.canWrite (reg z41 16+4) 4 = true := by
      rw [dest]
      exact store41
    rw [effect41 _ _ allowed, dest,
      show reg z41 17 = 1 from r41_17]
    rfl
  have run41 := one (s := z41) ⟨41, by decide⟩ image39 live pc41 eval41
  have image41 := image_write32 image39 a41 1
  have eval42 : run p.entry 42 z42 = z43 := by
    have dest : (reg z42 16+8) = (splitBlock s + 8) := by
      rw [show reg z42 16 = (splitBlock s) from (r42 16).trans r41_16]
    have allowed : z42.mem.canWrite (reg z42 16+8) 8 = true := by
      rw [dest]
      exact store42
    rw [effect42 _ _ allowed, dest,
      show reg z42 13 = reg s 13 from (r42 13).trans r41_13]
  have run42 := one (s := z42) ⟨42, by decide⟩ image41 live pc42 eval42
  have image42 := image_write64 image41 a42 (reg s 13)
  have eval43 : run p.entry 43 z43 = z44 := by
    have dest : (reg z43 16+16) = (splitBlock s + 16) := by
      rw [show reg z43 16 = (splitBlock s) from (r43 16).trans r41_16]
    have allowed : z43.mem.canWrite (reg z43 16+16) 8 = true := by
      rw [dest]
      exact store43
    rw [effect43 _ _ allowed, dest,
      show reg z43 13 = reg s 13 from (r43 13).trans r41_13]
  have run43 := one (s := z43) ⟨43, by decide⟩ image42 live pc43 eval43
  have image43 := image_write64 image42 a43 (reg s 13)
  have eval44 : run p.entry 44 z44 = z45 := by
    have dest : (reg z44 12 + (reg z44 9 <<< 3)) = (splitHead s) := by
      rw [show reg z44 12 = reg s 12 from (r44 12).trans r41_12,
        show reg z44 9 = (splitOrder s) from (r44 9).trans r41_9]
      rfl
    have allowed : z44.mem.canWrite (reg z44 12 + (reg z44 9 <<< 3)) 8 = true := by
      rw [dest]
      exact store44
    rw [effect44 _ _ allowed, dest,
      show reg z44 15 = (splitOffset s) from (r44 15).trans r41_15]
  have run44 := one (s := z44) ⟨44, by decide⟩ image43 live pc44 eval44
  have image44 := image_write64 image43 a44 (splitOffset s)
  have eval45 : run p.entry 45 z45 = z46 := by
    rw [effect45, pc45]
    apply congrArg z45.setPC
    unfold pcAt
    rw [BitVec.add_assoc]
    rfl
  have run45 := one (s := z45) ⟨45, by decide⟩ image44 live pc45 eval45
  have all := steps_append run33 (steps_append run34 (steps_append run35
    (steps_append run36 (steps_append run37 (steps_append run38 (steps_append run39
    (steps_append run40 (steps_append run41 (steps_append run42 (steps_append run43
    (steps_append run44 run45)))))))))))
  have r46 (i : BitVec 5) : reg z46 i = reg z41 i := by
    simp only [z46, z45, reg_pc, reg_advance, reg_mem, r44]
  have r41_10 : reg z41 10 = splitSize s := by
    simp only [z41, z40, z39, z38, z37, reg_advance, reg_mem,
      putReg_other _ _ _ _ (by decide : (10 : BitVec 5) ≠ 17),
      putReg_other _ _ _ _ (by decide : (10 : BitVec 5) ≠ 16),
      putReg_other _ _ _ _ (by decide : (10 : BitVec 5) ≠ 15),
      putReg_same _ _ _ (by decide : (10 : BitVec 5) ≠ 31)]
  refine ⟨z46, ?_, rfl, rfl, image44, rfl, rfl, rfl, (r46 _).trans r41_9, (r46 _).trans r41_10, ?_, rfl⟩
  · change Steps p.entry
      [plain p.entry 33, plain p.entry 34, plain p.entry 35, plain p.entry 36,
       plain p.entry 37, plain p.entry 38,
       ⟨pcAt p.entry 39, 4, some (.write, reg z39 16, 4)⟩,
       plain p.entry 40,
       ⟨pcAt p.entry 41, 4, some (.write, reg z41 16+4, 4)⟩,
       ⟨pcAt p.entry 42, 4, some (.write, reg z42 16+8, 8)⟩,
       ⟨pcAt p.entry 43, 4, some (.write, reg z43 16+16, 8)⟩,
       ⟨pcAt p.entry 44, 4, some (.write, reg z44 12 + (reg z44 9 <<< 3), 8)⟩,
       plain p.entry 45] s z46 at all
    simpa only [splitTrace, splitHead, r39_16, r41_16,
      show reg z42 16 = splitBlock s from (r42 16).trans r41_16,
      show reg z43 16 = splitBlock s from (r43 16).trans r41_16,
      show reg z44 12 = reg s 12 from (r44 12).trans r41_12,
      show reg z44 9 = splitOrder s from (r44 9).trans r41_9] using all
  · intro r o9 o10 o15 o16 o17
    exact (r46 r).trans (r41_other r o9 o10 o15 o16 o17)

end Quic.HeapAlloc.ARM64
