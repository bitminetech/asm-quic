import Proofs.QuicHeapAllocARM64Select

namespace Quic.HeapAlloc.ARM64
open Arm64 Registered Quic.Baseline

attribute [local irreducible] Memory.write32 Memory.write64

private theorem reg_advance (s : State) (r : BitVec 5) : reg s.advancePC r = reg s r := rfl
private theorem raw_advance (s : State) : s.advancePC.regs = s.regs := rfl
private theorem raw_pc (s : State) (pc : Word) : (s.setPC pc).regs = s.regs := rfl
private theorem raw_mem (s : State) (m : Memory) : (s.setMem m).regs = s.regs := rfl

private theorem raw_other (s : State) (r q : BitVec 5) (v : Word) (different : q ≠ r) :
    (putReg s r v).regs.read q = s.regs.read q := by
  by_cases zr : r = 31#5 <;> simp [putReg, State.writeReg64, RegFile.read, RegFile.write, zr, different]

private theorem reg_pc (s : State) (pc : Word) (r : BitVec 5) : reg (s.setPC pc) r = reg s r := rfl
private theorem reg_mem (s : State) (m : Memory) (r : BitVec 5) : reg (s.setMem m) r = reg s r := rfl

def allocationTail (p : Buffers) (block : Word) : List Event :=
  [⟨pcAt p.entry 46, 4, some (.write, block, 4)⟩,
   ⟨pcAt p.entry 47, 4, some (.write, block+4, 4)⟩,
   ⟨pcAt p.entry 48, 4, some (.read, p.state+960, 8)⟩, plain p.entry 49,
   ⟨pcAt p.entry 50, 4, some (.write, p.state+960, 8)⟩,
   plain p.entry 51, plain p.entry 52, plain p.entry 53,
   ⟨pcAt p.entry 55, 4, some (.write, p.payload, 8)⟩, plain p.entry 56, plain p.entry 57]

def headerMemory (s : State) : Memory :=
  (s.mem.write32 (reg s 1) ((reg s 11).truncate 32)).write32 (reg s 1 + 4) 0

private theorem next_site {base : Word} {i : Nat} {s : State} (pc : s.pc = pcAt base i) :
    s.advancePC.pc = pcAt base (i+1) := by
  change s.pc + 4#64 = _
  rw [pc]
  exact pc_plus base i 1

set_option maxHeartbeats 1000000 in
theorem finish_allocation {p : Buffers} {s : State}
    (img : HasImage p.entry s.mem) (live : s.status = .Running)
    (pc : s.pc = pcAt p.entry 46) (state : reg s 0 = p.state) (out : reg s 2 = p.payload)
    (headOrder : s.mem.canWrite (reg s 1) 4 = true)
    (headFlag : s.mem.canWrite (reg s 1 + 4) 4 = true)
    (usedRead : s.mem.canRead (p.state+960) 8 = true)
    (usedWrite : s.mem.canWrite (p.state+960) 8 = true)
    (outWrite : s.mem.canWrite p.payload 8 = true)
    (apartOrder : CodeApart p.entry (reg s 1) 4)
    (apartFlag : CodeApart p.entry (reg s 1+4) 4)
    (apartUsed : CodeApart p.entry (p.state+960) 8)
    (apartPayload : CodeApart p.entry p.payload 8) :
    let headers := headerMemory s
    let count := headers.read64 (p.state+960) + reg s 10
    let offset := reg s 1 - p.state + 16
    ∃ t, Steps p.entry (allocationTail p (reg s 1)) s t ∧
      t.pc = reg s 30 ∧ reg t 0 = 0 ∧
      t.mem = (headers.write64 (p.state+960) count).write64 p.payload offset ∧
      t.status = s.status ∧ t.sp = s.sp ∧ t.vregs = s.vregs ∧
      (∀ r : BitVec 5, r ≠ 0 → r ≠ 1 → r ≠ 9 → reg t r = reg s r) ∧
      t.regs.read 31 = s.regs.read 31 := by
  dsimp only
  let headers := headerMemory s
  let count := headers.read64 (p.state+960) + reg s 10
  let offset := reg s 1 - p.state + 16
  let a := (s.setMem (s.mem.write32 (reg s 1) ((reg s 11).truncate 32))).advancePC
  let b := (a.setMem headers).advancePC
  let c := (putReg b 9 (headers.read64 (p.state+960))).advancePC
  let d := (putReg c 9 count).advancePC
  let f := (d.setMem (headers.write64 (p.state+960) count)).advancePC
  let g := (putReg f 1 (reg s 1-p.state)).advancePC
  let h := (putReg g 1 offset).advancePC
  let j := h.setPC (pcAt p.entry 55)
  let k := (j.setMem ((headers.write64 (p.state+960) count).write64 p.payload offset)).advancePC
  let m := (putReg k 0 0).advancePC
  let t := m.setPC (reg s 30)
  have aPC : a.pc = pcAt p.entry 47 := next_site pc
  have bPC : b.pc = pcAt p.entry 48 := next_site aPC
  have cPC : c.pc = pcAt p.entry 49 := next_site bPC
  have dPC : d.pc = pcAt p.entry 50 := next_site cPC
  have fPC : f.pc = pcAt p.entry 51 := next_site dPC
  have gPC : g.pc = pcAt p.entry 52 := next_site fPC
  have hPC : h.pc = pcAt p.entry 53 := next_site gPC
  have kPC : k.pc = pcAt p.entry 56 := next_site (show j.pc = pcAt p.entry 55 from rfl)
  have mPC : m.pc = pcAt p.entry 57 := next_site kPC
  have dOther (r : BitVec 5) (ne : r ≠ 9) : reg d r = reg s r :=
    (putReg_other c 9 r count ne).trans (putReg_other b 9 r _ ne)
  have jOther (r : BitVec 5) (n1 : r ≠ 1) (n9 : r ≠ 9) : reg j r = reg s r := by
    change reg (putReg (putReg d 1 (reg s 1-p.state)) 1 offset) r = _
    rw [putReg_other _ _ _ _ n1, putReg_other _ _ _ _ n1]
    exact dOther r n9
  have d0 : reg d 0 = p.state := (dOther 0 (by decide)).trans state
  have d9 : reg d 9 = count := putReg_same _ _ _ (by decide)
  have j1 : reg j 1 = offset := putReg_same _ _ _ (by decide)
  have j2 : reg j 2 = p.payload := (jOther 2 (by decide) (by decide)).trans out
  have evalA : run p.entry 46 s = a := effect46 _ _ headOrder
  have evalB : run p.entry 47 a = b := by
    rw [effect47 _ _ (by
      change (s.mem.write32 _ _).canWrite (reg s 1 + 4) 4 = true
      rw [writable_write32]
      exact headFlag)]
    rfl
  have evalC : run p.entry 48 b = c := by
    rw [effect48 _ _ (by
      rw [show reg b 0 = p.state from state]
      change headers.canRead (p.state+960) 8 = true
      unfold headers headerMemory
      exact readable_write32 _ _ _ _ _ (readable_write32 _ _ _ _ _ usedRead)),
      show reg b 0 = p.state from state]
    rfl
  have evalD : run p.entry 49 c = d := by
    have c9 : reg c 9 = headers.read64 (p.state+960) := putReg_same b 9 _ (by decide)
    have c10 : reg c 10 = reg s 10 := putReg_other b 9 10 _ (by decide)
    rw [effect49, c9, c10]
  have evalF : run p.entry 50 d = f := by
    rw [effect50 _ _ (by
      rw [d0]
      change headers.canWrite (p.state+960) 8 = true
      simpa only [headers, headerMemory, writable_write32] using usedWrite), d0, d9]
    rfl
  have evalG : run p.entry 51 f = g := by
    have f0 : reg f 0 = p.state := by
      simpa only [f, reg_advance, reg_mem] using d0
    have f1 : reg f 1 = reg s 1 := by
      simpa only [f, reg_advance, reg_mem] using dOther 1 (by decide)
    rw [effect51, f0, f1]
  have evalH : run p.entry 52 g = h := by
    have g1 : reg g 1 = reg s 1-p.state := by
      dsimp only [g]
      rw [reg_advance, putReg_same _ _ _ (by decide)]
    rw [effect52, g1]
  have evalJ : run p.entry 53 h = j := by
    rw [effect53]
    rw [hPC]
    exact congrArg h.setPC (pc_plus p.entry 53 2)
  have evalK : run p.entry 55 j = k := by
    rw [effect55 _ _ (by
      rw [j2]
      change (headers.write64 _ _).canWrite p.payload 8 = true
      simpa only [headers, headerMemory, writable_write32, writable_write64] using outWrite), j2, j1]
    rfl
  have evalT : run p.entry 57 m = t := by
    rw [effect57]
    have m30 : reg m 30 = reg s 30 :=
      by
        dsimp only [m, k]
        rw [reg_advance, putReg_other _ _ _ _ (by decide), reg_advance, reg_mem]
        exact jOther 30 (by decide) (by decide)
    rw [m30]
  have imgA := image_write32 img apartOrder ((reg s 11).truncate 32)
  have imgB := image_write32 imgA apartFlag 0
  have imgF := image_write64 imgB apartUsed count
  have imgK := image_write64 imgF apartPayload offset
  have r0 := one (s := s) ⟨46, by decide⟩ img live pc evalA
  have r1 := one (s := a) ⟨47, by decide⟩ imgA live aPC evalB
  have r2 := one (s := b) ⟨48, by decide⟩ imgB live bPC evalC
  have r3 := one (s := c) ⟨49, by decide⟩ imgB live cPC evalD
  have r4 := one (s := d) ⟨50, by decide⟩ imgB live dPC evalF
  have r5 := one (s := f) ⟨51, by decide⟩ imgF live fPC evalG
  have r6 := one (s := g) ⟨52, by decide⟩ imgF live gPC evalH
  have r7 := one (s := h) ⟨53, by decide⟩ imgF live hPC evalJ
  have r8 := one (s := j) ⟨55, by decide⟩ imgF live rfl evalK
  have r9 := one (s := k) ⟨56, by decide⟩ imgK live kPC (effect56 p.entry k)
  have r10 := one (s := m) ⟨57, by decide⟩ imgK live mPC evalT
  have all := steps_append r0 (steps_append r1 (steps_append r2 (steps_append r3
    (steps_append r4 (steps_append r5 (steps_append r6 (steps_append r7
    (steps_append r8 (steps_append r9 r10)))))))))
  have t0 : reg t 0 = 0 := by
    simp only [t, m, reg_pc, reg_advance, putReg_same _ _ _ (by decide : (0 : BitVec 5) ≠ 31)]
  refine ⟨t, ?_, rfl, t0, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · change Steps p.entry
      [⟨pcAt p.entry 46, 4, some (.write, reg s 1, 4)⟩,
       ⟨pcAt p.entry 47, 4, some (.write, reg s 1+4, 4)⟩,
       ⟨pcAt p.entry 48, 4, some (.read, reg b 0+960, 8)⟩, plain p.entry 49,
       ⟨pcAt p.entry 50, 4, some (.write, reg d 0+960, 8)⟩,
       plain p.entry 51, plain p.entry 52, plain p.entry 53,
       ⟨pcAt p.entry 55, 4, some (.write, reg j 2, 8)⟩, plain p.entry 56, plain p.entry 57] s t at all
    simpa only [allocationTail, show reg b 0 = p.state from state, d0, j2] using all
  · intro r n0 n1 n9
    simp only [t, m, k, reg_pc, reg_advance, reg_mem, putReg_other _ _ _ _ n0]
    exact jOther r n1 n9
  · simp only [t, m, k, j, h, g, f, d, c, b, a, raw_advance, raw_pc, raw_mem,
      raw_other _ _ _ _ (by decide : (31 : BitVec 5) ≠ 0),
      raw_other _ _ _ _ (by decide : (31 : BitVec 5) ≠ 1),
      raw_other _ _ _ _ (by decide : (31 : BitVec 5) ≠ 9)]

end Quic.HeapAlloc.ARM64
