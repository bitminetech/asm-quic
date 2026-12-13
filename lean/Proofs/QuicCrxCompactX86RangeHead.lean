import Proofs.QuicCrxCompactX86ScanStart

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 5000000
set_option linter.unusedSimpArgs false

def rangeHeadTrace (base p : Word) : List Observation :=
  [idle base 38 7, readAt base 45 3 p 8, readAt base 48 4 (offset p 8) 8,
    idle base 52 3, idle base 55 6]

private theorem rangeHeadValues {os : OS} {l : Load os.profile} {s u : State}
    (entry : Entered (machine os) l s) (live : u.cpu.ms = none)
    (image : Image l.actualEntry u) (pc : u.cpu.rip = offset l.actualEntry 38)
    (first last : Word)
    (firstValue : first = word u.cpu.mem.read (offset u.cpu.regs.rdi rangesOffset))
    (lastValue : last = word u.cpu.mem.read (offset (offset u.cpu.regs.rdi rangesOffset) 8)) :
    let p := offset u.cpu.regs.rdi rangesOffset
    ∃ t, Chain ((machine os).step l) u (rangeHeadTrace l.actualEntry p) t ∧
      t.cpu.rip = offset l.actualEntry (if first.toNat < last.toNat then 61 else 324) ∧
      t.cpu.regs = {u.cpu.regs with r10 := p, r11 := first, rdx := last} ∧
      t.cpu.mem = u.cpu.mem ∧ t.cpu.ms = none ∧ frame u t := by
  dsimp only
  let base := l.actualEntry
  let p := offset u.cpu.regs.rdi rangesOffset
  let a := withPC (withRegs u {u.cpu.regs with r10 := p}) (offset base 45)
  let b := withPC (withRegs a {a.cpu.regs with r11 := first}) (offset base 48)
  let c := withPC (withRegs b {b.cpu.regs with rdx := last}) (offset base 52)
  let d := withPC (withFlags c (Flags.sub .q first last u.cpu.flags)) (offset base 55)
  let t := withPC d (offset base (if first.toNat < last.toNat then 61 else 324))
  have img : ∀ v : State, v.cpu.mem = u.cpu.mem → v.executable = u.executable → Image base v := by
    intro v hm he j
    rw [hm, he]
    exact image j
  have h0 := atStep (s := u) (t := a) ⟨8, by decide⟩ image live pc (bodyAway entry _)
    (o := idle base 38 7)
    (by change observe ⟨.lea .q .r10 {base := some .rdi, disp := 424}, 7⟩ u.cpu = _;
        simp [observe, idle, pc, base])
    (by change X86.step ⟨.lea .q .r10 {base := some .rdi, disp := 424}, 7⟩ u.cpu = _
        simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Cpu.setRip, Cpu.setReg, Ea.addr, Ea.offset,
          Regs.get, Regs.set, Value.writeView, withPC, withRegs, a, p, pc, base, rangesOffset, offset,
          BitVec.add_assoc]) rfl
  have h1 := atStep (s := a) (t := b) ⟨9, by decide⟩ (img a rfl rfl) live rfl (bodyAway entry _)
    (o := readAt base 45 3 p 8)
    (by change observe ⟨.mov .q (.reg .r11) (.mem {base := some .r10}), 3⟩ a.cpu = _
        simp [observe, readAt, a, withPC, withRegs, Ea.addr, Ea.offset, Regs.get])
    (by change X86.step ⟨.mov .q (.reg .r11) (.mem {base := some .r10}), 3⟩ a.cpu = _
        rw [stepLoadQ .r11 {base := some .r10} rfl a 3 live]
        simp [withPC, withRegs, a, b, firstValue, p, readWordLayout, Ea.addr, Ea.offset, Regs.get,
          Regs.set, offset, BitVec.add_assoc]) rfl
  let ea : Ea := {base := some .r10, disp := 8}
  have eaAddr : ea.addr b.cpu (offset b.cpu.rip 4) = offset p 8 := by
    simp [ea, Ea.addr, Ea.offset, Regs.get, b, a, withPC, withRegs, offset]
  let j : Fin rows.length := ⟨10, by decide⟩
  have loc : b.cpu.rip = offset base rows[j].1 := rfl
  have seen : observe rows[j].2.2 b.cpu = readAt base 48 4 (offset p 8) 8 := by
    change (⟨⟨.fetch, b.cpu.rip, 4⟩, [⟨.read, ea.addr b.cpu (offset b.cpu.rip 4), 8⟩], []⟩ : Observation) = _
    rw [eaAddr]
    rfl
  have next : X86.step rows[j].2.2 b.cpu = c.cpu := by
    change X86.step ⟨.mov .q (.reg .rdx) (.mem ea), 4⟩ b.cpu = _
    rw [stepLoadQ .rdx ea rfl b 4 live, eaAddr, ← readWordLayout]
    have advance : offset b.cpu.rip 4 = offset base 52 := by
      change offset (offset base 48) 4 = _
      simp [offset, BitVec.add_assoc]
    rw [advance]
    dsimp only [c]
    rw [lastValue]
    rfl
  have h2 := atStep (base := base) (stop := resume l) (s := b) (t := c) j
    (img b rfl rfl) live loc (bodyAway entry j) seen next rfl
  have h3 := atStep (base := base) (stop := resume l) (s := c) (t := d) ⟨11, by decide⟩ (img c rfl rfl) live rfl (bodyAway entry _)
    (o := idle base 52 3) rfl
    (by change X86.step ⟨.bin .cmp .q (.reg .r11) (.reg .rdx), 3⟩ c.cpu = _
        rw [stepCmpQ .r11 .rdx c 3 live]
        simp [withPC, withFlags, withRegs, a, b, c, d, Regs.get, offset, BitVec.add_assoc]) rfl
  have branch : X86.step ⟨.jcc .ae 263, 6⟩ d.cpu = t.cpu := by
    have target : offset d.cpu.rip 6 + 263 = offset base 324 := by
      change offset (offset base 55) 6 + 263 = _
      simp [offset, BitVec.add_assoc]
    rw [stepBranch .ae 263 d 6 live (fun _ => target ▸ entry.1.canonicalCode 324 (by decide)), target]
    have condition : Cc.eval .ae d.cpu.flags = decide (last.toNat ≤ first.toNat) := cmpAboveEq _ _ _
    rw [condition]
    by_cases valid : first.toNat < last.toNat
    · simp [Nat.not_le.mpr valid, t, valid, d, withPC, offset, BitVec.add_assoc]
    · simp [Nat.le_of_not_gt valid, t, valid]
  let j4 : Fin rows.length := ⟨12, by decide⟩
  have obs4 : observe rows[j4].2.2 d.cpu = idle base 55 6 := by
    change observe ⟨.jcc .ae 263, 6⟩ d.cpu = _
    simp [observe, idle, d, withPC]
  have pr4 : d.cpu.rip = offset base rows[j4].1 := rfl
  have out4 : {t with cpu := d.cpu} = d := by
    dsimp only [t, withPC]
  have branchRow : X86.step rows[j4].2.2 d.cpu = t.cpu := by
    change X86.step ⟨.jcc .ae 263, 6⟩ d.cpu = t.cpu
    exact branch
  have dLive : d.cpu.ms = none := live
  have dImage : Image base d := img d rfl rfl
  have dAway : offset base rows[j4].1 ≠ resume l := bodyAway entry j4
  have h4 : Chain (step base (resume l)) d [idle base 55 6] t := by
    exact atStep j4 dImage dLive pr4 dAway obs4 branchRow out4
  refine ⟨t, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact chainAppend h0 (chainAppend h1 (chainAppend h2 (chainAppend h3 h4)))
  · rfl
  · dsimp only [t, d, c, b, a, withPC, withFlags, withRegs]
  · rfl
  · exact live
  · refine ⟨?_, ?_, ?_⟩
    · dsimp only [t, d, c, b, a, withPC, withFlags, withRegs]
    · change (Flags.sub .q first last u.cpu.flags).df = u.cpu.flags.df
      simp only [Flags.sub, Flags.fromResult]
    · dsimp only [t, d, c, b, a, withPC, withRegs, withFlags]

theorem rangeHead {os : OS} {l : Load os.profile} {s u : State}
    (entry : Entered (machine os) l s) (live : u.cpu.ms = none)
    (image : Image l.actualEntry u) (pc : u.cpu.rip = offset l.actualEntry 38) :
    let p := offset u.cpu.regs.rdi rangesOffset
    let first := word u.cpu.mem.read p
    let last := word u.cpu.mem.read (offset p 8)
    ∃ t, Chain ((machine os).step l) u (rangeHeadTrace l.actualEntry p) t ∧
      t.cpu.rip = offset l.actualEntry (if first.toNat < last.toNat then 61 else 324) ∧
      t.cpu.regs = {u.cpu.regs with r10 := p, r11 := first, rdx := last} ∧
      t.cpu.mem = u.cpu.mem ∧ t.cpu.ms = none ∧ frame u t :=
  rangeHeadValues entry live image pc _ _ rfl rfl

end Quic.CrxCompact.X86_64
