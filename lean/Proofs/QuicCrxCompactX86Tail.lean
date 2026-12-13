import Proofs.QuicCrxCompactX86Absolute

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

private theorem imageAfter {base : Word} {s t : State} (image : Image base s)
    (memory : t.cpu.mem = s.cpu.mem) (abi : frame s t) : Image base t := by
  intro j
  have exec := congrArg State.executable abi.2.2
  change t.executable = s.executable at exec
  rw [memory, exec]
  exact image j

def tailSite (origin taken stop : Word) : Nat :=
  if stop.toNat < taken.toNat ∨
    Quic.Reference.CrxCompact.maxCryptoOffset < origin.toNat + stop.toNat then 324
  else if Quic.Reference.CrxCompact.capacity < stop.toNat then 318
  else if taken = 0#64 then 330 else 175

def tailTrace (base origin taken stop : Word) : List Observation :=
  [idle base 122 3, idle base 125 6] ++
    if stop.toNat < taken.toNat then []
    else absoluteTrace base origin stop ++
      if Quic.Reference.CrxCompact.maxCryptoOffset < origin.toNat + stop.toNat then []
      else [idle base 153 7, idle base 160 6] ++
        if Quic.Reference.CrxCompact.capacity < stop.toNat then [] else [idle base 166 3, idle base 169 6]

theorem validationTail {os : OS} {l : Load os.profile} {s u : State}
    (entry : Entered (machine os) l s) (live : u.cpu.ms = none)
    (image : Image l.actualEntry u) (pc : u.cpu.rip = offset l.actualEntry 122) :
    ∃ t, Chain ((machine os).step l) u
      (tailTrace l.actualEntry u.cpu.regs.rax u.cpu.regs.r9 u.cpu.regs.rdx) t ∧
      t.cpu.rip = offset l.actualEntry (tailSite u.cpu.regs.rax u.cpu.regs.r9 u.cpu.regs.rdx) ∧
      t.cpu.regs.rax = u.cpu.regs.rax ∧ t.cpu.regs.rdx = u.cpu.regs.rdx ∧
      t.cpu.regs.r9 = u.cpu.regs.r9 ∧ t.cpu.regs.r8 = u.cpu.regs.r8 ∧
      t.cpu.mem = u.cpu.mem ∧ t.cpu.ms = none ∧ frame u t := by
  let base := l.actualEntry
  let origin := u.cpu.regs.rax
  let taken := u.cpu.regs.r9
  let stop := u.cpu.regs.rdx
  let badPrefix := stop.toNat < taken.toNat
  let badAbsolute := Quic.Reference.CrxCompact.maxCryptoOffset < origin.toNat + stop.toNat
  let shortage := Quic.Reference.CrxCompact.capacity < stop.toNat
  have site : tailSite origin taken stop =
      (if badPrefix ∨ badAbsolute then 324 else if shortage then 318 else if taken = 0#64 then 330 else 175) := rfl
  have target (i j : Nat) (d : Val) (k : Nat)
      (h : BitVec.ofNat 64 (i+j) + d = BitVec.ofNat 64 k) :
      offset (offset base i) j + d = offset base k := by
    rw [offsetAdd]
    simp only [offset, BitVec.add_assoc, h]
  obtain ⟨a, arun, apc, aregs, amem, alive, aframe⟩ :=
    fetchedCompareBranch entry live image ⟨30, by decide⟩ ⟨31, by decide⟩ .r9 (.reg .rdx)
      3 6 .a 193 rfl rfl pc rfl 324 (target 125 6 193 324 rfl) (by decide)
  have apc' : a.cpu.rip = (if badPrefix then offset base 324 else offset base 131) := by
    rw [apc, cmpAbove]
    change (if decide badPrefix then offset base 324 else offset base 131) = _
    simp
  by_cases prefixOK : badPrefix
  · refine ⟨a, ?_, ?_, ?_, ?_, ?_, ?_, amem, alive, aframe⟩
    · change Chain ((machine os).step l) u (tailTrace base origin taken stop) a
      unfold tailTrace
      rw [if_pos prefixOK]
      exact arun
    · change a.cpu.rip = offset base (tailSite origin taken stop)
      simp only [apc', site, prefixOK, true_or, if_true]
    all_goals rw [aregs]
  have aNext : a.cpu.rip = offset base 131 := apc'.trans (if_neg prefixOK)
  obtain ⟨b, brun, bpc, borigin, bstop, btaken, bcount, bmem, blive, bframe⟩ :=
    absoluteTail entry alive (imageAfter image amem aframe) aNext
  have brun' : Chain ((machine os).step l) a (absoluteTrace base origin stop) b := by
    simpa only [aregs] using brun
  have bpc' : b.cpu.rip = offset base (if badAbsolute then 324 else 153) := by
    simpa only [aregs] using bpc
  rw [aregs] at borigin bstop btaken bcount
  have bmem' := bmem.trans amem
  have bframe' := frameTrans aframe bframe
  by_cases absoluteOK : badAbsolute
  · refine ⟨b, ?_, ?_, borigin, bstop, btaken, bcount, bmem', blive, bframe'⟩
    · change Chain ((machine os).step l) u (tailTrace base origin taken stop) b
      unfold tailTrace
      rw [if_neg prefixOK, if_pos absoluteOK, List.append_nil]
      exact chainAppend arun brun'
    · change b.cpu.rip = offset base (tailSite origin taken stop)
      simp only [bpc', site, prefixOK, absoluteOK, false_or, if_true]
  have bNext : b.cpu.rip = offset base 153 := by rw [bpc', if_neg absoluteOK]
  obtain ⟨c, crun, cpc, cregs, cmem, clive, cframe⟩ :=
    fetchedCompareBranch entry blive (imageAfter image bmem' bframe') ⟨37, by decide⟩ ⟨38, by decide⟩
      .rdx (.imm 4080) 7 6 .a 152 rfl rfl bNext rfl 318 (target 160 6 152 318 rfl) (by decide)
  have cpc' : c.cpu.rip = (if shortage then offset base 318 else offset base 166) := by
    rw [cpc, cmpAbove]
    change (if decide (4080 < b.cpu.regs.rdx.toNat) then offset base 318 else offset base 166) = _
    rw [bstop]
    simp [shortage, stop, Quic.Reference.CrxCompact.capacity]
  have cmem' := cmem.trans bmem'
  have cframe' := frameTrans bframe' cframe
  by_cases room : shortage
  · refine ⟨c, ?_, ?_, ?_, ?_, ?_, ?_, cmem', clive, cframe'⟩
    · change Chain ((machine os).step l) u (tailTrace base origin taken stop) c
      unfold tailTrace
      rw [if_neg prefixOK, if_neg absoluteOK, if_pos room, List.append_nil]
      exact chainAppend arun (chainAppend brun' crun)
    · change c.cpu.rip = offset base (tailSite origin taken stop)
      simp only [cpc', site, prefixOK, absoluteOK, room, false_or, if_false, if_true]
    all_goals rw [cregs]; assumption
  have cNext : c.cpu.rip = offset base 166 := cpc'.trans (if_neg room)
  obtain ⟨t, trun, tpc, tregs, tmem, tlive, tframe⟩ :=
    fetchedTestBranch entry clive (imageAfter image cmem' cframe') ⟨39, by decide⟩ ⟨40, by decide⟩
      .r9 3 6 false 155 rfl rfl cNext rfl 330 (target 169 6 155 330 rfl) (by decide)
  refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_, tmem.trans cmem', tlive, frameTrans cframe' tframe⟩
  · change Chain ((machine os).step l) u (tailTrace base origin taken stop) t
    unfold tailTrace
    rw [if_neg prefixOK, if_neg absoluteOK, if_neg room]
    exact chainAppend arun (chainAppend brun' (chainAppend crun trun))
  · rw [tpc]
    change (if decide (c.cpu.regs.r9 ≠ 0#64) = false then offset base 330 else offset base 175) =
      offset base (tailSite origin taken stop)
    rw [cregs, btaken]
    rw [site]
    change (if decide (taken ≠ 0#64) = false then offset base 330 else offset base 175) = _
    by_cases zero : taken = 0#64 <;> simp [prefixOK, absoluteOK, room, zero]
  all_goals rw [tregs, cregs]; assumption

end Quic.CrxCompact.X86_64
