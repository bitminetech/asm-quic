import Proofs.QuicCrxCompactX86ReadOnly

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

def scanNextTrace (base slot : Word) (separate ordered : Bool) : List Observation :=
  [idle base 92 4, readAt base 96 3 slot 8, idle base 99 3, idle base 102 6] ++
    if separate then
      [readAt base 108 4 (offset slot 8) 8, idle base 112 3, idle base 115 2] ++
        (if ordered then [] else [idle base 117 5])
    else []

theorem scanNext {os : OS} {l : Load os.profile} {s u : State}
    (entry : Entered (machine os) l s) (live : u.cpu.ms = none)
    (image : Image l.actualEntry u) (pc : u.cpu.rip = offset l.actualEntry 92)
    (slot first last : Word) (slotEq : slot = offset u.cpu.regs.r10 16)
    (firstEq : first = word u.cpu.mem.read slot)
    (lastEq : last = word u.cpu.mem.read (offset slot 8)) :
    let separate := decide (u.cpu.regs.rdx.toNat < first.toNat)
    let ordered := decide (first.toNat < last.toNat)
    ∃ t, Chain ((machine os).step l) u (scanNextTrace l.actualEntry slot separate ordered) t ∧
      t.cpu.rip = offset l.actualEntry (if separate && ordered then 87 else 324) ∧
      t.cpu.regs = {u.cpu.regs with r10 := slot, r11 := first, rdx := if separate then last else u.cpu.regs.rdx} ∧
      t.cpu.mem = u.cpu.mem ∧ t.cpu.ms = none ∧ frame u t := by
  dsimp only
  let base := l.actualEntry
  let separate := decide (u.cpu.regs.rdx.toNat < first.toNat)
  let ordered := decide (first.toNat < last.toNat)
  obtain ⟨a, arun, apc, aregs, amem, alive, aframe⟩ :=
    addingQ entry live image ⟨22, by decide⟩ .r10 (.imm 16) 4 (by unfold Scratch; decide)
      rfl pc
  have aregs' : a.cpu.regs = {u.cpu.regs with r10 := slot} := by
    rw [aregs, slotEq]
    rfl
  have eaStart : ({base := some .r10} : Ea).addr a.cpu (offset a.cpu.rip 3) = slot := by
    simp [Ea.addr, Ea.offset, aregs', Regs.get]
  obtain ⟨b, brun, bpc, bregs, bmem, blive, bframe⟩ :=
    loadingQ entry alive (frameImage image amem aframe) ⟨23, by decide⟩ .r11 {base := some .r10}
      3 (by unfold Scratch; decide)
      rfl rfl apc slot eaStart
  have bregs' : b.cpu.regs = {u.cpu.regs with r10 := slot, r11 := first} := by
    rw [bregs, aregs', amem, ← firstEq]
    rfl
  have bmem' := bmem.trans amem
  have bframe' := frameTrans aframe bframe
  obtain ⟨c, crun, cpc, cregs, cmem, clive, cframe⟩ :=
    fetchedCompareBranch entry blive (frameImage image bmem' bframe') ⟨24, by decide⟩ ⟨25, by decide⟩
      .rdx (.reg .r11) 3 6 .ae 216 rfl rfl bpc rfl 324 (branchTarget base 102 6 216 324 rfl) (by decide)
  have cpc' : c.cpu.rip = (if separate then offset base 108 else offset base 324) := by
    rw [cpc, cmpAboveEq]
    change (if decide (b.cpu.regs.r11.toNat ≤ b.cpu.regs.rdx.toNat)
      then offset base 324 else offset base 108) = _
    rw [bregs']
    by_cases h : u.cpu.regs.rdx.toNat < first.toNat
    · simp [separate, h, Nat.not_le.mpr h]
    · simp [separate, h, Nat.le_of_not_gt h]
  have cframe' := frameTrans bframe' cframe
  have cmem' := cmem.trans bmem'
  have cregs' := cregs.trans bregs'
  have chain := chainAppend arun (chainAppend brun crun)
  by_cases apart : separate = true
  · have next : c.cpu.rip = offset base 108 := by rw [cpc', if_pos apart]
    have eaEnd : ({base := some .r10, disp := 8} : Ea).addr c.cpu (offset c.cpu.rip 4) = offset slot 8 := by
      simp [Ea.addr, Ea.offset, cregs', Regs.get, offset]
    obtain ⟨d, drun, dpc, dregs, dmem, dlive, dframe⟩ :=
      loadingQ entry clive (frameImage image cmem' cframe') ⟨26, by decide⟩ .rdx {base := some .r10, disp := 8}
        4 (by unfold Scratch; decide) rfl rfl next (offset slot 8) eaEnd
    have dregs' : d.cpu.regs = {u.cpu.regs with r10 := slot, r11 := first, rdx := last} := by
      rw [dregs, cregs', cmem', ← lastEq]
      rfl
    have dframe' := frameTrans cframe' dframe
    have dmem' := dmem.trans cmem'
    obtain ⟨e, erun, epc, eregs, emem, elive, eframe⟩ :=
      fetchedCompareBranch entry dlive (frameImage image dmem' dframe') ⟨27, by decide⟩ ⟨28, by decide⟩
        .r11 (.reg .rdx) 3 2 .b (-30) rfl rfl dpc rfl 87 (branchTarget base 115 2 (-30) 87 rfl) (by decide)
    have epc' : e.cpu.rip = (if ordered then offset base 87 else offset base 117) := by
      rw [epc, cmpBelow]
      change (if decide (d.cpu.regs.r11.toNat < d.cpu.regs.rdx.toNat) then offset base 87 else offset base 117) = _
      rw [dregs']
    have eframe' := frameTrans dframe' eframe
    have emem' := emem.trans dmem'
    have eregs' := eregs.trans dregs'
    have tail := chainAppend drun erun
    by_cases okay : ordered = true
    · refine ⟨e, ?_, ?_, ?_, emem', elive, eframe'⟩
      · change Chain ((machine os).step l) u (scanNextTrace base slot separate ordered) e
        simp only [scanNextTrace, apart, okay, if_true, List.append_nil]
        exact chainAppend chain tail
      · change e.cpu.rip = offset base (if separate && ordered then 87 else 324)
        simp only [epc', apart, okay, Bool.and_self, if_true]
      · change e.cpu.regs = {u.cpu.regs with r10 := slot, r11 := first, rdx := if separate then last else u.cpu.regs.rdx}
        rw [if_pos apart]
        exact eregs'
    · let t := withPC e (offset base 324)
      have jump := jumping entry elive (frameImage image emem' eframe') ⟨29, by decide⟩ 5 202 324
        rfl (epc'.trans (if_neg okay)) (branchTarget base 117 5 202 324 rfl) (by decide)
      refine ⟨t, ?_, ?_, ?_, emem', elive, ?_⟩
      · change Chain ((machine os).step l) u (scanNextTrace base slot separate ordered) t
        simp only [scanNextTrace, apart, okay, if_true, if_false]
        exact chainAppend chain (chainAppend tail jump)
      · change offset base 324 = offset base (if separate && ordered then 87 else 324)
        simp only [apart, okay, Bool.true_and, Bool.false_eq_true, if_false]
      · change e.cpu.regs = {u.cpu.regs with r10 := slot, r11 := first, rdx := if separate then last else u.cpu.regs.rdx}
        rw [if_pos apart]
        exact eregs'
      · exact eframe'
  · refine ⟨c, ?_, ?_, ?_, cmem', clive, cframe'⟩
    · change Chain ((machine os).step l) u (scanNextTrace base slot separate ordered) c
      simp only [scanNextTrace, apart, if_false, List.append_nil]
      exact chain
    · change c.cpu.rip = offset base (if separate && ordered then 87 else 324)
      have sep : separate = false := Bool.eq_false_iff.mpr apart
      simp only [cpc', sep, Bool.false_and, Bool.false_eq_true, if_false]
    · change c.cpu.regs = {u.cpu.regs with r10 := slot, r11 := first, rdx := if separate then last else u.cpu.regs.rdx}
      rw [if_neg apart]
      exact cregs'

end Quic.CrxCompact.X86_64
