import Proofs.QuicCrxCompactX86Arithmetic

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

def absoluteTrace (base origin stop : Word) : List Observation :=
  [idle base 131 3, idle base 134 3, idle base 137 6] ++
    if 2^64 ≤ origin.toNat + stop.toNat then [] else [idle base 143 4, idle base 147 6]

theorem absoluteTail {os : OS} {l : Load os.profile} {s u : State}
    (entry : Entered (machine os) l s) (live : u.cpu.ms = none)
    (image : Image l.actualEntry u) (pc : u.cpu.rip = offset l.actualEntry 131) :
    ∃ t, Chain ((machine os).step l) u (absoluteTrace l.actualEntry u.cpu.regs.rax u.cpu.regs.rdx) t ∧
      t.cpu.rip = offset l.actualEntry
        (if Quic.Reference.CrxCompact.maxCryptoOffset < u.cpu.regs.rax.toNat + u.cpu.regs.rdx.toNat
          then 324 else 153) ∧
      t.cpu.regs.rax = u.cpu.regs.rax ∧ t.cpu.regs.rdx = u.cpu.regs.rdx ∧
      t.cpu.regs.r9 = u.cpu.regs.r9 ∧ t.cpu.regs.r8 = u.cpu.regs.r8 ∧
      t.cpu.mem = u.cpu.mem ∧ t.cpu.ms = none ∧ frame u t := by
  let base := l.actualEntry
  let origin := u.cpu.regs.rax
  let stop := u.cpu.regs.rdx
  let sum := origin + stop
  let a := withPC (withRegs u {u.cpu.regs with r11 := origin}) (offset base 134)
  let b := added a .r11 stop 3
  let overflow := 2^64 ≤ origin.toNat + stop.toNat
  let c := withPC b (offset base (if overflow then 324 else 143))
  have aStep : X86.step ⟨.mov .q (.reg .r11) (.reg .rax), 3⟩ u.cpu = a.cpu := by
    rw [stepMovQ .r11 .rax u 3 live, pc, offsetAdd]
    rfl
  have e0 := atStep (base := base) (stop := resume l) (s := u) (t := a) ⟨32, by decide⟩
    image live pc (bodyAway entry _) (o := idle base 131 3)
    (by change observe ⟨.mov .q (.reg .r11) (.reg .rax), 3⟩ u.cpu = _; simp [observe, idle, pc, base])
    aStep rfl
  have e1 := atStep (base := base) (stop := resume l) (s := a) (t := b) ⟨33, by decide⟩
    image live rfl (bodyAway entry _) (o := idle base 134 3) rfl
    (by change X86.step ⟨.bin .add .q (.reg .r11) (.reg .rdx), 3⟩ a.cpu = _
        exact stepAddQ a .r11 (.reg .rdx) 3 live) rfl
  have bpc : b.cpu.rip = offset base 137 := by
    change offset (offset base 134) 3 = _
    rw [offsetAdd]
  have carry : Cc.eval .b b.cpu.flags = decide overflow := addCarry origin stop u.cpu.flags
  have ct : offset b.cpu.rip 6 + 181 = offset base 324 := by
    rw [bpc, offsetAdd]
    simp [offset, BitVec.add_assoc]
  have e2 := atStep (base := base) (stop := resume l) (s := b) (t := c) ⟨34, by decide⟩
    image live bpc (bodyAway entry _) (o := idle base 137 6)
    (by change observe ⟨.jcc .b 181, 6⟩ b.cpu = _; simp [observe, idle, bpc])
    (by change X86.step ⟨.jcc .b 181, 6⟩ b.cpu = _
        rw [stepBranch .b 181 b 6 live (fun _ => ct ▸ entry.1.canonicalCode 324 (by decide)),
          ct, carry, bpc, offsetAdd]
        by_cases h : overflow <;> simp [c, h])
    (by dsimp only [c, withPC])
  have cFrame : frame u c := by
    refine ⟨?_, ?_, rfl⟩
    · dsimp only [c, b, a, added, withPC, withRegs, withFlags, Regs.set]
    · change (Flags.add .q origin stop u.cpu.flags).df = u.cpu.flags.df
      simp [Flags.add, Flags.fromResult]
  have chain := chainAppend e0 (chainAppend e1 e2)
  by_cases big : overflow
  · have limit : Quic.Reference.CrxCompact.maxCryptoOffset < origin.toNat + stop.toNat :=
      (absoluteEndBranch origin stop).mp (.inl big)
    refine ⟨c, ?_, ?_, rfl, rfl, rfl, rfl, rfl, live, cFrame⟩
    · change Chain ((machine os).step l) u (absoluteTrace base origin stop) c
      unfold absoluteTrace
      rw [if_pos big]
      exact chain
    · change offset base (if overflow then 324 else 143) = _
      change offset base (if overflow then 324 else 143) =
        offset base (if Quic.Reference.CrxCompact.maxCryptoOffset < origin.toNat + stop.toNat then 324 else 153)
      rw [if_pos big, if_pos limit]
  let d := shifted62 c .r11
  let high := sum >>> (62 : Nat) ≠ 0#64
  let t := withPC d (offset base (if high then 324 else 153))
  have cpc : c.cpu.rip = offset base 143 := by
    change offset base (if overflow then 324 else 143) = _
    rw [if_neg big]
  have dpc : d.cpu.rip = offset base 147 := by
    change offset c.cpu.rip 4 = _
    rw [cpc, offsetAdd]
  have highFlag : Cc.eval .ne d.cpu.flags = decide high := shifted62NotZero c .r11
  have dt : offset d.cpu.rip 6 + 171 = offset base 324 := by
    rw [dpc, offsetAdd]
    simp [offset, BitVec.add_assoc]
  have e3 := atStep (base := base) (stop := resume l) (s := c) (t := d) ⟨35, by decide⟩
    image live cpc (bodyAway entry _) (o := idle base 143 4)
    (by change observe ⟨.shift .shr .q (.reg .r11) (.imm8 62), 4⟩ c.cpu = _
        simp [observe, idle, cpc])
    (stepShift62 c .r11 live) rfl
  have e4 := atStep (base := base) (stop := resume l) (s := d) (t := t) ⟨36, by decide⟩
    image live dpc (bodyAway entry _) (o := idle base 147 6)
    (by change observe ⟨.jcc .ne 171, 6⟩ d.cpu = _; simp [observe, idle, dpc])
    (by change X86.step ⟨.jcc .ne 171, 6⟩ d.cpu = _
        rw [stepBranch .ne 171 d 6 live (fun _ => dt ▸ entry.1.canonicalCode 324 (by decide)),
          dt, highFlag, dpc, offsetAdd]
        by_cases h : high <;> simp [t, h])
    (by dsimp only [t, withPC])
  refine ⟨t, ?_, ?_, rfl, rfl, rfl, rfl, rfl, live, frameTrans cFrame ?_⟩
  · have trace : absoluteTrace base origin stop = [idle base 131 3, idle base 134 3, idle base 137 6,
        idle base 143 4, idle base 147 6] := by
      unfold absoluteTrace
      rw [if_neg big]
      rfl
    rw [trace]
    exact chainAppend chain (chainAppend e3 e4)
  · have invalid : high ↔ Quic.Reference.CrxCompact.maxCryptoOffset < origin.toNat + stop.toNat := by
      have check := absoluteEndBranch origin stop
      change (overflow ∨ high) ↔ _ at check
      simpa [big] using check
    change offset base (if high then 324 else 153) =
      offset base (if Quic.Reference.CrxCompact.maxCryptoOffset < origin.toNat + stop.toNat then 324 else 153)
    simp only [invalid]
  · refine ⟨?_, ?_, rfl⟩
    · dsimp only [t, d, withPC, shifted62, Cpu.undefBit, Regs.set]
    · change (Flags.shiftFlags .shr .q sum (sum >>> (62 : Nat)) 62 _ _ _ c.cpu.flags).df = c.cpu.flags.df
      rfl

end Quic.CrxCompact.X86_64
