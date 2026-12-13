import Proofs.QuicCrxCompactX86RetireHead

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 2400000
set_option linter.unusedSimpArgs false

def slidePair (m : Bytes) (p q : Word) : Bytes :=
  encodeWord (encodeWord m p (word m q)) (offset p 8) (word m (offset q 8))

def slideTestTrace (base : Word) : List Observation := [idle base 289 3, idle base 292 2]

def slideStepTrace (base p q : Word) : List Observation :=
  [readAt base 294 4 q 8, readAt base 298 4 (offset q 8) 8, writeAt base 302 3 p 8,
    writeAt base 305 4 (offset p 8) 8, idle base 309 4, idle base 313 3, idle base 316 2]

theorem slideStep {os : OS} {l : Load os.profile} {s u : State}
    (entry : Entered (machine os) l s) (live : u.cpu.ms = none)
    (image : Image l.actualEntry u) (pc : u.cpu.rip = offset l.actualEntry 294)
    (i : Nat) (within : i < 3) (ptr : u.cpu.regs.r10 = slotAt (key l s).space i) :
    let p := slotAt (key l s).space i
    let q := slotAt (key l s).space (i+1)
    ∃ t, Chain ((machine os).step l) u (slideStepTrace l.actualEntry p q) t ∧
      t.cpu.rip = offset l.actualEntry 289 ∧ t.cpu.regs.r10 = q ∧
      t.cpu.regs.r8 = u.cpu.regs.r8 - 1 ∧ t.cpu.mem.read = slidePair u.cpu.mem.read p q ∧
      t.cpu.ms = none ∧ Image l.actualEntry t ∧ frame u t := by
  dsimp only
  let base := l.actualEntry
  let p := slotAt (key l s).space i
  let q := slotAt (key l s).space (i+1)
  have next : offset p 16 = q := by
    unfold p q slotAt
    rw [offsetAdd, show rangesOffset+16*i+16 = rangesOffset+16*(i+1) by omega]
  have addr (a : State) (r : a.cpu.regs.r10 = p) (d n : Nat) :
      ({base := some .r10, disp := BitVec.ofNat 64 d} : Ea).addr a.cpu (offset a.cpu.rip n) = offset p d := by
    simp [Ea.addr, Ea.offset, Regs.get, r, offset]
  obtain ⟨a, arun, apc, aregs, amem, alive, aframe⟩ :=
    loadingQ entry live image ⟨70, by decide⟩ .rax {base := some .r10, disp := 16}
      4 (by unfold Scratch; decide) rfl rfl pc q (by rw [← next]; exact addr u ptr 16 4)
  have addrLast : offset p 24 = offset q 8 := by rw [← next, offsetAdd]
  have aPtr : a.cpu.regs.r10 = p := by rw [aregs]; exact ptr
  obtain ⟨b, brun, bpc, bregs, bmem, blive, bframe⟩ :=
    loadingQ entry alive (frameImage image amem aframe) ⟨71, by decide⟩ .rcx {base := some .r10, disp := 24}
      4 (by unfold Scratch; decide) rfl rfl apc (offset q 8) (by rw [← addrLast]; exact addr a aPtr 24 4)
  have bPtr : b.cpu.regs.r10 = p := by rw [bregs]; exact aPtr
  have baseApart : ∀ j (k : Fin x86Bytes.length), j < 8 → offset p j ≠ offset base k := by
    exact spaceWordImageApart entry _ (by unfold rangesOffset spaceSize; omega)
  have bframe' := frameTrans aframe bframe
  have bmem' := bmem.trans amem
  obtain ⟨c, crun, cpc, cregs, cmem, clive, cimage, cframe⟩ :=
    storingQ entry blive (frameImage image bmem' bframe') ⟨72, by decide⟩ {base := some .r10}
      (.reg .rax) 3 rfl rfl bpc p (by simpa only [offsetZero] using addr b bPtr 0 3) baseApart
  have cPtr : c.cpu.regs.r10 = p := by rw [cregs]; exact bPtr
  have endApart : ∀ j (k : Fin x86Bytes.length), j < 8 → offset (offset p 8) j ≠ offset base k := by
    have last : offset p 8 = offset (key l s).space (rangesOffset+16*i+8) := offsetAdd _ _ _
    rw [last]
    exact spaceWordImageApart entry _ (by unfold rangesOffset spaceSize; omega)
  obtain ⟨d, drun, dpc, dregs, dmem, dlive, dimage, dframe⟩ :=
    storingQ entry clive cimage ⟨73, by decide⟩ {base := some .r10, disp := 8} (.reg .rcx) 4
      rfl rfl cpc (offset p 8) (addr c cPtr 8 4) endApart
  obtain ⟨e, erun, epc, eregs, emem, elive, eframe⟩ :=
    addingQ entry dlive dimage ⟨74, by decide⟩ .r10 (.imm 16) 4 (by unfold Scratch; decide) rfl dpc
  obtain ⟨f, frun, fpc, fregs, fmem, flive, fframe⟩ :=
    decOnly entry elive (frameImage dimage emem eframe) ⟨75, by decide⟩ .r8 3
      (by unfold Scratch; decide) rfl epc
  let t := withPC f (offset base 289)
  have fimage := frameImage (frameImage dimage emem eframe) fmem fframe
  have jump := jumping entry flive fimage ⟨76, by decide⟩ 2 (-29) 289 rfl fpc
    (branchTarget base 316 2 (-29) 289 rfl) (by decide)
  refine ⟨t, chainAppend arun (chainAppend brun (chainAppend crun
    (chainAppend drun (chainAppend erun (chainAppend frun jump))))), rfl,
    ?_, ?_, ?_, flive, fimage, frameTrans bframe' (frameTrans cframe (frameTrans dframe (frameTrans eframe fframe)))⟩
  · change f.cpu.regs.r10 = q
    rw [fregs, eregs, dregs, cregs]
    change offset b.cpu.regs.r10 16 = q
    rw [bPtr, next]
  · change f.cpu.regs.r8 = _
    rw [fregs, eregs, dregs, cregs, bregs, aregs]
    rfl
  · change f.cpu.mem.read = _
    rw [fmem, emem, dmem, cmem]
    simp [Source.read, Regs.get, Regs.set, cregs, bregs, aregs, amem, bmem', slidePair]
    rfl

def slideRest (space : Word) : Nat → Nat → Bytes → Bytes
  | 0, _, mem => mem
  | n+1, i, mem => slideRest space n (i+1) (slidePair mem (slotAt space i) (slotAt space (i+1)))

def slideRestTrace (base space : Word) : Nat → Nat → List Observation
  | 0, _ => slideTestTrace base
  | n+1, i => slideTestTrace base ++ slideStepTrace base (slotAt space i) (slotAt space (i+1)) ++
      slideRestTrace base space n (i+1)

theorem slideLoop {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s) (n i : Nat) (total : i+n ≤ 3)
    {u : State} (live : u.cpu.ms = none) (image : Image l.actualEntry u)
    (pc : u.cpu.rip = offset l.actualEntry 289) (count : u.cpu.regs.r8 = BitVec.ofNat 64 n)
    (ptr : u.cpu.regs.r10 = slotAt (key l s).space i) :
    ∃ t, Chain ((machine os).step l) u (slideRestTrace l.actualEntry (key l s).space n i) t ∧
      t.cpu.rip = offset l.actualEntry 330 ∧
      t.cpu.mem.read = slideRest (key l s).space n i u.cpu.mem.read ∧
      t.cpu.ms = none ∧ Image l.actualEntry t ∧ frame u t := by
  induction n generalizing i u with
  | zero =>
    obtain ⟨t, run, pc', regs', mem, live', frame'⟩ :=
      fetchedTestBranch entry live image ⟨68, by decide⟩ ⟨69, by decide⟩ .r8 3 2 false 36
        rfl rfl pc rfl 330 (branchTarget l.actualEntry 292 2 36 330 rfl) (by decide)
    change t.cpu.rip = (if decide (u.cpu.regs.r8 ≠ 0#64) = false then offset l.actualEntry 330
      else offset l.actualEntry 294) at pc'
    rw [count] at pc'
    exact ⟨t, run, pc', by rw [mem]; rfl, live', frameImage image mem frame', frame'⟩
  | succ n ih =>
    let base := l.actualEntry
    obtain ⟨a, arun, apc, aregs, amem, alive, aframe⟩ :=
      fetchedTestBranch entry live image ⟨68, by decide⟩ ⟨69, by decide⟩ .r8 3 2 false 36
        rfl rfl pc rfl 330 (branchTarget base 292 2 36 330 rfl) (by decide)
    have nonzero : u.cpu.regs.r8 ≠ 0#64 := by
      rw [count]
      intro eq
      have v := congrArg BitVec.toNat eq
      rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at v
      change n+1 = 0 at v
      omega
    have nextPC : a.cpu.rip = offset base 294 := by
      change a.cpu.rip = (if decide (u.cpu.regs.r8 ≠ 0#64) = false then offset base 330 else offset base 294) at apc
      simp [apc, nonzero]
    obtain ⟨b, brun, bpc, bptr, bcount, bmem, blive, bimage, bframe⟩ :=
      slideStep entry alive (frameImage image amem aframe) nextPC i (by omega) (by rw [aregs]; exact ptr)
    have count' : b.cpu.regs.r8 = BitVec.ofNat 64 n := by
      rw [bcount, aregs, count, BitVec.ofNat_add]
      bv_omega
    obtain ⟨t, trun, tpc, tmem, tlive, timage, tframe⟩ := ih (i+1) (by omega) blive bimage bpc count' bptr
    refine ⟨t, chainAppend (chainAppend arun brun) trun, tpc, ?_, tlive, timage,
      frameTrans aframe (frameTrans bframe tframe)⟩
    rw [tmem, bmem, amem]
    rfl

end Quic.CrxCompact.X86_64
