import Proofs.QuicCrxCompactX86ShiftHead

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

def shiftNextTrace (base p : Word) : List Observation :=
  [idle base 249 4, readWriteAt base 253 3 p 8, readWriteAt base 256 4 (offset p 8) 8, idle base 260 2]

def shiftDecTrace (base : Word) : List Observation := [idle base 244 3, idle base 247 2]

theorem shiftNext {os : OS} {l : Load os.profile} {s u : State}
    (entry : Entered (machine os) l s) (live : u.cpu.ms = none)
    (image : Image l.actualEntry u) (pc : u.cpu.rip = offset l.actualEntry 249)
    (i : Nat) (bound : i < 3)
    (ptr : u.cpu.regs.r10 = slotAt (key l s).space i) :
    let p := slotAt (key l s).space (i+1)
    ∃ t, Chain ((machine os).step l) u (shiftNextTrace l.actualEntry p) t ∧
      t.cpu.rip = offset l.actualEntry 244 ∧ t.cpu.regs = {u.cpu.regs with r10 := p} ∧
      t.cpu.mem.read = shiftPair u.cpu.mem.read p u.cpu.regs.r9 false ∧
      t.cpu.ms = none ∧ Image l.actualEntry t ∧ frame u t := by
  dsimp only
  let p := slotAt (key l s).space (i+1)
  let base := l.actualEntry
  obtain ⟨a, arun, apc, aregs, amem, alive, aframe⟩ :=
    addingQ entry live image ⟨59, by decide⟩ .r10 (.imm 16) 4 (by unfold Scratch; decide) rfl pc
  have pNext : offset (slotAt (key l s).space i) 16 = p := by
    unfold p slotAt
    rw [offsetAdd]
    rw [show rangesOffset+16*i+16 = rangesOffset+16*(i+1) by omega]
  have aregs' : a.cpu.regs = {u.cpu.regs with r10 := p} := by
    rw [aregs]
    change {u.cpu.regs with r10 := offset u.cpu.regs.r10 16} = _
    rw [ptr, pNext]
  have addr : ({base := some .r10} : Ea).addr a.cpu (offset a.cpu.rip 3) = p := by
    simp [Ea.addr, Ea.offset, aregs', Regs.get]
  have headApart : ∀ j (k : Fin x86Bytes.length), j < 8 → offset p j ≠ offset base k := by
    exact spaceWordImageApart entry _ (by unfold rangesOffset spaceSize; omega)
  obtain ⟨b, brun, bpc, bregs, bmem, blive, bimage, bframe⟩ :=
    subtractingMemQ entry alive (frameImage image amem aframe) ⟨60, by decide⟩
      {base := some .r10} .r9 3 rfl rfl apc p addr headApart
  have bregs' := bregs.trans aregs'
  have addrEnd : ({base := some .r10, disp := 8} : Ea).addr b.cpu (offset b.cpu.rip 4) = offset p 8 := by
    simp [Ea.addr, Ea.offset, bregs', Regs.get, offset]
  have endApart : ∀ j (k : Fin x86Bytes.length), j < 8 → offset (offset p 8) j ≠ offset base k := by
    have endAddr : offset p 8 = offset (key l s).space (rangesOffset+16*(i+1)+8) := by
      unfold p slotAt
      rw [offsetAdd]
    rw [endAddr]
    exact spaceWordImageApart entry _ (by unfold rangesOffset spaceSize; omega)
  obtain ⟨c, crun, cpc, cregs, cmem, clive, cimage, cframe⟩ :=
    subtractingMemQ entry blive bimage ⟨61, by decide⟩ {base := some .r10, disp := 8} .r9 4
      rfl rfl bpc (offset p 8) addrEnd endApart
  let t := withPC c (offset base 244)
  have jump := jumping entry clive cimage ⟨62, by decide⟩ 2 (-18) 244 rfl cpc
    (branchTarget base 260 2 (-18) 244 rfl) (by decide)
  refine ⟨t, chainAppend arun (chainAppend brun (chainAppend crun jump)), rfl, cregs.trans bregs',
    ?_, clive, cimage, frameTrans aframe (frameTrans bframe cframe)⟩
  change c.cpu.mem.read = _
  rw [cmem, bmem, amem]
  simp only [bregs', aregs', Regs.get, shiftPair, Bool.false_eq_true, if_false,
    readWordAfterOther _ _ _ _ (adjacentWords p)]
  rfl

def shiftRest (space taken : Word) : Nat → Nat → Bytes → Bytes
  | 0, _, mem => mem
  | n+1, i, mem => shiftRest space taken n (i+1) (shiftPair mem (slotAt space (i+1)) taken false)

def shiftRestTrace (base space : Word) : Nat → Nat → List Observation
  | 0, _ => shiftDecTrace base
  | n+1, i => shiftDecTrace base ++ shiftNextTrace base (slotAt space (i+1)) ++ shiftRestTrace base space n (i+1)

theorem shiftLoop {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) (n i : Nat) (total : i+n ≤ 3)
    {u : State} (live : u.cpu.ms = none) (image : Image l.actualEntry u)
    (pc : u.cpu.rip = offset l.actualEntry 244) (count : u.cpu.regs.rcx = BitVec.ofNat 64 (n+1))
    (ptr : u.cpu.regs.r10 = slotAt (key l s).space i) :
    ∃ t, Chain ((machine os).step l) u (shiftRestTrace l.actualEntry (key l s).space n i) t ∧
      t.cpu.rip = offset l.actualEntry 262 ∧ t.cpu.regs.r8 = u.cpu.regs.r8 ∧
      t.cpu.mem.read = shiftRest (key l s).space u.cpu.regs.r9 n i u.cpu.mem.read ∧
      t.cpu.ms = none ∧ Image l.actualEntry t ∧ frame u t := by
  induction n generalizing i u with
  | zero =>
    obtain ⟨t, run, pc', regs', mem, live', frame'⟩ :=
      decBranch entry live image ⟨57, by decide⟩ ⟨58, by decide⟩ .rcx 3 2
        (by unfold Scratch; decide) 13 rfl rfl pc rfl 262 (branchTarget l.actualEntry 247 2 13 262 rfl)
        (by decide)
    change t.cpu.rip = (if u.cpu.regs.rcx - 1 = 0#64 then offset l.actualEntry 262 else offset l.actualEntry 249) at pc'
    rw [count] at pc'
    refine ⟨t, run, pc', ?_, ?_, live', frameImage image mem frame', frame'⟩
    · rw [regs']; rfl
    · rw [mem]; rfl
  | succ n ih =>
    let base := l.actualEntry
    obtain ⟨a, arun, apc, aregs, amem, alive, aframe⟩ :=
      decBranch entry live image ⟨57, by decide⟩ ⟨58, by decide⟩ .rcx 3 2
        (by unfold Scratch; decide) 13 rfl rfl pc rfl 262 (branchTarget base 247 2 13 262 rfl) (by decide)
    have dec : u.cpu.regs.rcx - 1 = BitVec.ofNat 64 (n+1) := by
      rw [count]
      change BitVec.ofNat 64 (n+1+1) - 1 = BitVec.ofNat 64 (n+1)
      rw [BitVec.ofNat_add]
      bv_omega
    have nonzero : BitVec.ofNat 64 (n+1) ≠ 0#64 := by
      intro eq
      have v := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at v
      change n+1 = 0 at v
      omega
    have nextPC : a.cpu.rip = offset base 249 := by
      change a.cpu.rip = (if u.cpu.regs.rcx - 1 = 0#64 then offset base 262 else offset base 249) at apc
      rw [apc, dec, if_neg nonzero]
    obtain ⟨b, brun, bpc, bregs, bmem, blive, bimage, bframe⟩ :=
      shiftNext entry alive (frameImage image amem aframe) nextPC i (by omega) (by rw [aregs]; exact ptr)
    have count' : b.cpu.regs.rcx = BitVec.ofNat 64 (n+1) := by
      rw [bregs, aregs]
      exact dec
    have ptr' : b.cpu.regs.r10 = slotAt (key l s).space (i+1) := by rw [bregs]
    obtain ⟨t, trun, tpc, tcnt, tmem, tlive, timage, tframe⟩ :=
      ih (i+1) (by omega) blive bimage bpc count' ptr'
    refine ⟨t, chainAppend (chainAppend arun brun) trun, tpc, ?_, ?_, tlive, timage,
      frameTrans aframe (frameTrans bframe tframe)⟩
    · rw [tcnt, bregs, aregs]; rfl
    · rw [tmem, bmem, amem, bregs, aregs]
      rfl

end Quic.CrxCompact.X86_64
