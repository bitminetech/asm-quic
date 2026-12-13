import Proofs.QuicCrxCompactX86CopyPhase

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

theorem leaRanges {os : OS} {l : Load os.profile} {s u : State}
    (entry : Entered (machine os) l s) (live : u.cpu.ms = none) (image : Image l.actualEntry u)
    (j : Fin rows.length)
    (ins : rows[j].2.2 = ⟨.lea .q .r10 {base := some .rdi, disp := 424}, 7⟩)
    (pc : u.cpu.rip = offset l.actualEntry rows[j].1) :
    ∃ t, Chain ((machine os).step l) u [idle l.actualEntry rows[j].1 7] t ∧
      t.cpu.rip = offset l.actualEntry (rows[j].1+7) ∧
      t.cpu.regs = {u.cpu.regs with r10 := offset u.cpu.regs.rdi rangesOffset} ∧
      t.cpu.mem = u.cpu.mem ∧ t.cpu.ms = none ∧ frame u t := by
  let t := withPC (withRegs u {u.cpu.regs with r10 := offset u.cpu.regs.rdi rangesOffset})
    (offset l.actualEntry (rows[j].1+7))
  refine ⟨t, ?_, rfl, rfl, rfl, live, ?_, rfl, rfl⟩
  · exact atStep j image live pc (bodyAway entry _)
      (by rw [ins]; simp [observe, idle, pc])
      (by rw [ins]; simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg,
        Ea.addr, Ea.offset, Regs.get, Regs.set, Value.writeView, t, withPC, withRegs, rangesOffset,
        pc, offset, BitVec.ofNat_add, BitVec.add_assoc]) rfl
  · dsimp only [t, withPC, withRegs]

def shiftHeadTrace (base p : Word) : List Observation :=
  [idle base 223 7, idle base 230 3, writeAt base 233 7 p 8, readWriteAt base 240 4 (offset p 8) 8]

def shiftPair (m : Bytes) (p taken : Word) (first : Bool) : Bytes :=
  encodeWord (encodeWord m p (if first then 0 else word m p - taken))
    (offset p 8) (word m (offset p 8) - taken)

theorem adjacentWords (p : Word) (i j : Nat) (hi : i < 8) (hj : j < 8) :
    offset (offset p 8) i ≠ offset p j := by
  rw [offsetAdd]
  intro eq
  have bits : BitVec.ofNat 64 (8+i) = BitVec.ofNat 64 j := by
    unfold offset at eq
    bv_omega
  have nat := congrArg BitVec.toNat bits
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at nat
  omega

theorem readWordAfterOther (m : Bytes) (p q v : Word)
    (apart : ∀ i j, i < 8 → j < 8 → offset q i ≠ offset p j) :
    word (encodeWord m p v) q = word m q := by
  unfold word
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] from rfl]
  simp only [List.foldl_cons, List.foldl_nil,
    encodeWordUnchanged _ _ _ _ (fun j hj => apart 0 j (by decide) hj),
    encodeWordUnchanged _ _ _ _ (fun j hj => apart 1 j (by decide) hj),
    encodeWordUnchanged _ _ _ _ (fun j hj => apart 2 j (by decide) hj),
    encodeWordUnchanged _ _ _ _ (fun j hj => apart 3 j (by decide) hj),
    encodeWordUnchanged _ _ _ _ (fun j hj => apart 4 j (by decide) hj),
    encodeWordUnchanged _ _ _ _ (fun j hj => apart 5 j (by decide) hj),
    encodeWordUnchanged _ _ _ _ (fun j hj => apart 6 j (by decide) hj),
    encodeWordUnchanged _ _ _ _ (fun j hj => apart 7 j (by decide) hj)]

theorem shiftHead {os : OS} {l : Load os.profile} {s u : State}
    (entry : Entered (machine os) l s) (live : u.cpu.ms = none)
    (image : Image l.actualEntry u) (pc : u.cpu.rip = offset l.actualEntry 223)
    (space : u.cpu.regs.rdi = (key l s).space) :
    let p := offset (key l s).space rangesOffset
    ∃ t, Chain ((machine os).step l) u (shiftHeadTrace l.actualEntry p) t ∧
      t.cpu.rip = offset l.actualEntry 244 ∧
      t.cpu.regs = {u.cpu.regs with rcx := u.cpu.regs.r8, r10 := p} ∧
      t.cpu.mem.read = shiftPair u.cpu.mem.read p u.cpu.regs.r9 true ∧
      t.cpu.ms = none ∧ Image l.actualEntry t ∧ frame u t := by
  dsimp only
  let p := offset (key l s).space rangesOffset
  obtain ⟨a, arun, apc, aregs, amem, alive, aframe⟩ := leaRanges entry live image ⟨53, by decide⟩ rfl pc
  obtain ⟨b, brun, bpc, bregs, bmem, blive, bframe⟩ :=
    movingQ entry alive (frameImage image amem aframe) ⟨54, by decide⟩ .rcx .r8 3
      (by unfold Scratch; decide) rfl apc
  have bregs' : b.cpu.regs = {u.cpu.regs with rcx := u.cpu.regs.r8, r10 := p} := by
    rw [bregs, aregs, space]
    rfl
  have address : ({base := some .r10} : Ea).addr b.cpu (offset b.cpu.rip 7) = p := by
    simp [Ea.addr, Ea.offset, Regs.get, bregs']
  obtain ⟨c, crun, cpc, cregs, cmem, clive, cimage, cframe⟩ :=
    storingQ entry blive (frameImage image (bmem.trans amem) (frameTrans aframe bframe))
      ⟨55, by decide⟩ {base := some .r10} (.imm 0) 7 rfl rfl bpc p address
      (spaceWordImageApart entry rangesOffset (by decide))
  have cregs' := cregs.trans bregs'
  have address' : ({base := some .r10, disp := 8} : Ea).addr c.cpu (offset c.cpu.rip 4) = offset p 8 := by
    simp [Ea.addr, Ea.offset, Regs.get, cregs', offset]
  have apart : ∀ i (j : Fin x86Bytes.length), i < 8 →
      offset (offset p 8) i ≠ offset l.actualEntry j := by
    have e : offset p 8 = offset (key l s).space (rangesOffset+8) := offsetAdd _ _ _
    rw [e]
    exact spaceWordImageApart entry (rangesOffset+8) (by decide)
  obtain ⟨t, trun, tpc, tregs, tmem, tlive, timage, tframe⟩ :=
    subtractingMemQ entry clive cimage ⟨56, by decide⟩ {base := some .r10, disp := 8} .r9 4
      rfl rfl cpc (offset p 8) address' apart
  refine ⟨t, chainAppend arun (chainAppend brun (chainAppend crun trun)), tpc, tregs.trans cregs',
    ?_, tlive, timage, frameTrans aframe (frameTrans bframe (frameTrans cframe tframe))⟩
  rw [tmem, cmem, bmem, amem]
  simp only [Source.read, cregs', Regs.get, shiftPair, if_true,
    readWordAfterOther _ _ _ _ (adjacentWords p)]
  rfl

end Quic.CrxCompact.X86_64
