import Proofs.QuicCrxCompactX86Stores

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 1700000
set_option linter.unusedSimpArgs false

def publishTrace (base space : Word) : List Observation :=
  [idle base 175 3, writeAt base 178 7 (offset space baseOffset) 8,
    writeAt base 185 11 (offset space takenOffset) 8]

def headerView (m : Bytes) (space origin : Word) : Bytes :=
  encodeWord (encodeWord m (offset space baseOffset) origin) (offset space takenOffset) 0

theorem publishHeader {os : OS} {l : Load os.profile} {s u : State}
    (entry : Entered (machine os) l s) (live : u.cpu.ms = none)
    (image : Image l.actualEntry u) (pc : u.cpu.rip = offset l.actualEntry 175)
    (spaceReg : u.cpu.regs.rdi = (key l s).space) :
    ∃ t, Chain ((machine os).step l) u (publishTrace l.actualEntry u.cpu.regs.rdi) t ∧
      t.cpu.rip = offset l.actualEntry 196 ∧
      t.cpu.regs = {u.cpu.regs with rax := u.cpu.regs.rax + u.cpu.regs.r9} ∧
      t.cpu.mem.read = headerView u.cpu.mem.read u.cpu.regs.rdi (u.cpu.regs.rax + u.cpu.regs.r9) ∧
      t.cpu.ms = none ∧ Image l.actualEntry t ∧ frame u t := by
  let space := u.cpu.regs.rdi
  let origin := u.cpu.regs.rax + u.cpu.regs.r9
  obtain ⟨a, arun, apc, aregs, amem, alive, aframe⟩ :=
    addingQ entry live image ⟨41, by decide⟩ .rax (.reg .r9) 3 (by unfold Scratch; decide) rfl pc
  have aregs' : a.cpu.regs = {u.cpu.regs with rax := origin} := aregs
  have address (q : State) (r : q.cpu.regs.rdi = space) (d n : Nat) :
      ({base := some .rdi, disp := BitVec.ofNat 64 d} : Ea).addr q.cpu (offset q.cpu.rip n) = offset space d := by
    simp [Ea.addr, Ea.offset, Regs.get, r, offset]
  have apartBase : ∀ i (k : Fin x86Bytes.length), i < 8 →
      offset (offset space baseOffset) i ≠ offset l.actualEntry k := by
    intro i k h
    change offset (offset u.cpu.regs.rdi baseOffset) i ≠ _
    rw [spaceReg]
    exact spaceWordImageApart entry baseOffset (by decide) i k h
  obtain ⟨b, brun, bpc, bregs, bmem, blive, bimage, bframe⟩ :=
    storingQ entry alive (frameImage image amem aframe) ⟨42, by decide⟩
      {base := some .rdi, disp := 400} (.reg .rax) 7 rfl rfl apc (offset space baseOffset)
      (address a (by rw [aregs']) 400 7) apartBase
  have bregs' := bregs.trans aregs'
  have apartTaken : ∀ i (k : Fin x86Bytes.length), i < 8 →
      offset (offset space takenOffset) i ≠ offset l.actualEntry k := by
    intro i k h
    change offset (offset u.cpu.regs.rdi takenOffset) i ≠ _
    rw [spaceReg]
    exact spaceWordImageApart entry takenOffset (by decide) i k h
  obtain ⟨t, trun, tpc, tregs, tmem, tlive, timage, tframe⟩ :=
    storingQ entry blive bimage ⟨43, by decide⟩ {base := some .rdi, disp := 408} (.imm 0) 11
      rfl rfl bpc (offset space takenOffset) (address b (by rw [bregs']) 408 11) apartTaken
  refine ⟨t, chainAppend arun (chainAppend brun trun), tpc, tregs.trans bregs', ?_, tlive, timage,
    frameTrans aframe (frameTrans bframe tframe)⟩
  rw [tmem, bmem, amem]
  simp only [Source.read, Regs.get, aregs']
  rfl

end Quic.CrxCompact.X86_64
