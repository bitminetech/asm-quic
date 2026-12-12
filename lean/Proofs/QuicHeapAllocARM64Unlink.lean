import Proofs.QuicHeapAllocARM64Select

namespace Quic.HeapAlloc.ARM64
open Arm64 Registered Quic.Baseline

def unlinkPrefix (p : Buffers) (chosen nextField : Word) : List Event :=
  [⟨pcAt p.entry 24, 4, some (.read, p.state + 944, 8)⟩, plain p.entry 25, plain p.entry 26,
    ⟨pcAt p.entry 27, 4, some (.read, nextField, 8)⟩,
    ⟨pcAt p.entry 28, 4, some (.write, chosen, 8)⟩, plain p.entry 29, plain p.entry 30]

private theorem advance_site {base : Word} {i : Nat} {s : State} (pc : s.pc = pcAt base i) :
    s.advancePC.pc = pcAt base (i+1) := by
  change s.pc + 4#64 = _
  rw [pc]
  exact pc_plus base i 1

set_option maxHeartbeats 3000000 in
theorem unlink_prefix {p : Buffers} {s : State}
    (img : HasImage p.entry s.mem) (live : s.status = .Running) (pc : s.pc = pcAt p.entry 24)
    (state : reg s 0 = p.state) (startRead : s.mem.canRead (p.state + 944) 8 = true)
    (nextRead : s.mem.canRead (p.state + s.mem.read64 (p.state + 944) + reg s 14 + 8) 8 = true)
    (headWrite : s.mem.canWrite (headPtr s) 8 = true) (apart : CodeApart p.entry (headPtr s) 8) :
    let start := p.state + s.mem.read64 (p.state + 944)
    let block := start + reg s 14
    let nextField := block + 8
    let next := s.mem.read64 nextField
    ∃ t, Steps p.entry (unlinkPrefix p (headPtr s) nextField) s t ∧
      t.pc = pcAt p.entry (if next = reg s 13 then 33 else 31) ∧
      t.mem = s.mem.write64 (headPtr s) next ∧ HasImage p.entry t.mem ∧
      t.status = s.status ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧
      reg t 1 = block ∧ reg t 8 = start ∧ reg t 15 = next ∧
      (∀ r : BitVec 5, r ≠ 1 → r ≠ 8 → r ≠ 15 → reg t r = reg s r) ∧
      t.regs.read 31 = s.regs.read 31 := by
  dsimp only
  let start := p.state + s.mem.read64 (p.state + 944)
  let block := start + reg s 14
  let next := s.mem.read64 (block + 8)
  let a := (putReg s 8 (s.mem.read64 (p.state + 944))).advancePC
  let b := (putReg a 8 start).advancePC
  let c := (putReg b 1 block).advancePC
  let d := (putReg c 15 next).advancePC
  let f := (d.setMem (s.mem.write64 (headPtr s) next)).advancePC
  let g := (f.setPState (compareFlags next (reg s 13))).advancePC
  let t := g.setPC (pcAt p.entry (if next = reg s 13 then 33 else 31))
  have aPC : a.pc = pcAt p.entry 25 := advance_site pc
  have bPC : b.pc = pcAt p.entry 26 := advance_site aPC
  have cPC : c.pc = pcAt p.entry 27 := advance_site bPC
  have dPC : d.pc = pcAt p.entry 28 := advance_site cPC
  have fPC : f.pc = pcAt p.entry 29 := advance_site dPC
  have gPC : g.pc = pcAt p.entry 30 := advance_site fPC
  have aOther (r : BitVec 5) (o8 : r ≠ 8) : reg a r = reg s r := putReg_other _ _ _ _ o8
  have bOther (r : BitVec 5) (o8 : r ≠ 8) : reg b r = reg s r :=
    (putReg_other _ _ _ _ o8).trans (aOther r o8)
  have cOther (r : BitVec 5) (o1 : r ≠ 1) (o8 : r ≠ 8) : reg c r = reg s r :=
    (putReg_other _ _ _ _ o1).trans (bOther r o8)
  have dOther (r : BitVec 5) (o1 : r ≠ 1) (o8 : r ≠ 8) (o15 : r ≠ 15) : reg d r = reg s r :=
    (putReg_other _ _ _ _ o15).trans (cOther r o1 o8)
  have b8 : reg b 8 = start := putReg_same _ _ _ (by decide)
  have c1 : reg c 1 = block := putReg_same _ _ _ (by decide)
  have d15 : reg d 15 = next := putReg_same _ _ _ (by decide)
  have dHead : headPtr d = headPtr s := by
    unfold headPtr
    rw [dOther 12 (by decide) (by decide) (by decide), dOther 9 (by decide) (by decide) (by decide)]
  have evalA : run p.entry 24 s = a := by
    rw [effect24 _ _ (by rw [state]; exact startRead), state]
  have evalB : run p.entry 25 a = b := by
    rw [effect25, aOther 0 (by decide), state, show reg a 8 = _ from putReg_same _ _ _ (by decide)]
  have evalC : run p.entry 26 b = c := by rw [effect26, b8, bOther 14 (by decide)]
  have evalD : run p.entry 27 c = d := by
    rw [effect27 _ _ (by rw [c1]; exact nextRead), c1]
    rfl
  have evalF : run p.entry 28 d = f := by
    rw [effect28 _ _ (by change d.mem.canWrite (headPtr d) 8 = true; rw [dHead]; exact headWrite)]
    change (d.setMem (d.mem.write64 (headPtr d) (reg d 15))).advancePC = _
    rw [dHead, d15]
    rfl
  have evalG : run p.entry 29 f = g := by
    rw [effect29, show reg f 15 = next from d15,
      show reg f 13 = reg s 13 from dOther 13 (by decide) (by decide) (by decide)]
  have evalT : run p.entry 30 g = t := by
    rw [effect30, branchEQ _ next (reg s 13) _ rfl]
    by_cases stop : next = reg s 13
    · simp only [if_pos stop, t, gPC]
      rw [show pcAt p.entry 30 + 12 = pcAt p.entry 33 from pc_plus p.entry 30 3]
    · simp only [if_neg stop, t]
      unfold State.advancePC
      rw [gPC, show pcAt p.entry 30 + 4#64 = pcAt p.entry 31 from pc_plus p.entry 30 1]
      rfl
  have newImage := image_write64 img apart next
  have r0 := one ⟨24, by decide⟩ img live pc evalA
  have r1 := one (s := a) ⟨25, by decide⟩ img live aPC evalB
  have r2 := one (s := b) ⟨26, by decide⟩ img live bPC evalC
  have r3 := one (s := c) ⟨27, by decide⟩ img live cPC evalD
  have r4 := one (s := d) ⟨28, by decide⟩ img live dPC evalF
  have r5 := one (s := f) ⟨29, by decide⟩ newImage live fPC evalG
  have r6 := one (s := g) ⟨30, by decide⟩ newImage live gPC evalT
  have all := steps_append r0 (steps_append r1 (steps_append r2
    (steps_append r3 (steps_append r4 (steps_append r5 r6)))))
  refine ⟨t, ?_, rfl, rfl, newImage, rfl, rfl, rfl, ?_, ?_, d15, dOther, rfl⟩
  · change Steps p.entry
      [⟨pcAt p.entry 24, 4, some (.read, reg s 0 + 944, 8)⟩, plain p.entry 25, plain p.entry 26,
       ⟨pcAt p.entry 27, 4, some (.read, reg c 1 + 8, 8)⟩,
       ⟨pcAt p.entry 28, 4, some (.write, headPtr d, 8)⟩, plain p.entry 29, plain p.entry 30] s t at all
    simpa only [state, c1, dHead, unlinkPrefix] using all
  · change reg (putReg c 15 next) 1 = _
    rw [putReg_other _ _ _ _ (by decide), c1]
  · change reg (putReg (putReg b 1 block) 15 next) 8 = _
    rw [putReg_other _ _ _ _ (by decide), putReg_other _ _ _ _ (by decide), b8]

end Quic.HeapAlloc.ARM64
