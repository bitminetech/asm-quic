import Proofs.QuicCrxCompactX86Scalar

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def headTrace (k : Public) : List Observation :=
  [readAt k.entry 0 7 (offset k.space countOffset) 8, idle k.entry 7 4,
    idle k.entry 11 6, readAt k.entry 17 7 (offset k.space baseOffset) 8,
    readAt k.entry 24 7 (offset k.space takenOffset) 8]

theorem readHeader {os : OS} {l : Load os.profile} {s : State}
    (entry : Entered (machine os) l s)
    (fit : (word s.cpu.mem.read (offset s.cpu.regs.rdi countOffset)).toNat ≤ 4) :
    ∃ t : State, Chain ((machine os).step l) s (headTrace (key l s)) t ∧
      t.cpu.rip = offset l.actualEntry 31 ∧
      t.cpu.regs = {s.cpu.regs with
        r8 := word s.cpu.mem.read (offset s.cpu.regs.rdi countOffset),
        rax := word s.cpu.mem.read (offset s.cpu.regs.rdi baseOffset),
        r9 := word s.cpu.mem.read (offset s.cpu.regs.rdi takenOffset)} ∧
      t.cpu.flags = Flags.sub .q (word s.cpu.mem.read (offset s.cpu.regs.rdi countOffset)) 4 s.cpu.flags ∧
      {t.cpu with regs := s.cpu.regs, rip := s.cpu.rip, flags := s.cpu.flags} = s.cpu ∧
      {t with cpu := s.cpu} = s := by
  let k := key l s
  let count := s.cpu.mem.readSize .q (offset k.space countOffset)
  let base := s.cpu.mem.readSize .q (offset k.space baseOffset)
  let taken := s.cpu.mem.readSize .q (offset k.space takenOffset)
  let a := withPC (withRegs s {s.cpu.regs with r8 := count}) (offset k.entry 7)
  let b := withPC (withFlags a (Flags.sub .q count 4 s.cpu.flags)) (offset k.entry 11)
  let c := withPC b (offset k.entry 17)
  let d := withPC (withRegs c {c.cpu.regs with rax := base}) (offset k.entry 24)
  let t := withPC (withRegs d {d.cpu.regs with r9 := taken}) (offset k.entry 31)
  have inRange : count.toNat ≤ 4 := by simpa [count, k, key, ← readWordLayout] using fit
  have notAbove : Cc.eval .a b.cpu.flags = false := by
    change Cc.eval .a (Flags.sub .q count 4 s.cpu.flags) = false
    rw [cmpAbove]
    exact decide_eq_false (by simpa using inRange)
  have img : ∀ u : State, u.cpu.mem = s.cpu.mem → u.executable = s.executable → Image k.entry u := by
    intro u hm he j
    rw [hm, he]
    exact entry.1.image j
  have pc : s.cpu.rip = offset k.entry 0 := by rw [offsetZero]; exact entry.1.pc
  have e0 := atStep (s := s) (t := a) ⟨0, by decide⟩ entry.1.image entry.1.live pc (bodyAway entry _)
      (o := readAt k.entry 0 7 (offset k.space countOffset) 8)
      (by change observe ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 416}), 7⟩ s.cpu = _
          simp [observe, pc, readAt, k, key, countOffset, offset, Ea.addr, Ea.offset, Regs.get])
      (by change X86.step ⟨.mov .q (.reg .r8) (.mem {base := some .rdi, disp := 416}), 7⟩ s.cpu = _
          rw [stepLoadQ .r8 {base := some .rdi, disp := 416} rfl s 7 entry.1.live]
          simp [withPC, withRegs, a, pc, count, k, key, countOffset, offset, Ea.addr, Ea.offset, Regs.get,
            Regs.set]) rfl
  have e1 := atStep (s := a) (t := b) ⟨1, by decide⟩ (img a rfl rfl) entry.1.live rfl (bodyAway entry _)
      (o := idle k.entry 7 4) rfl
      (by change X86.step ⟨.bin .cmp .q (.reg .r8) (.imm 4), 4⟩ a.cpu = _
          rw [stepCmpImmQ .r8 4 a 4 entry.1.live]
          simp [withPC, withFlags, withRegs, a, b, Regs.get, offset, BitVec.add_assoc]) rfl
  have e2 := atStep (s := b) (t := c) ⟨2, by decide⟩ (img b rfl rfl) entry.1.live rfl (bodyAway entry _)
      (o := idle k.entry 11 6) rfl
      (by change X86.step ⟨.jcc .a 307, 6⟩ b.cpu = _
          rw [stepBranch .a 307 b 6 entry.1.live (by simp [notAbove])]
          simp only [notAbove, Bool.false_eq_true, if_false]
          simp [withPC, c, b, offset, BitVec.add_assoc]) rfl
  have e3 := atStep (s := c) (t := d) ⟨3, by decide⟩ (img c rfl rfl) entry.1.live rfl (bodyAway entry _)
      (o := readAt k.entry 17 7 (offset k.space baseOffset) 8)
      (by change observe ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 400}), 7⟩ c.cpu = _
          simp [observe, readAt, c, c, b, a, withPC, withRegs, withFlags, k, key, baseOffset,
            offset, Ea.addr, Ea.offset, Regs.get])
      (by change X86.step ⟨.mov .q (.reg .rax) (.mem {base := some .rdi, disp := 400}), 7⟩ c.cpu = _
          rw [stepLoadQ .rax {base := some .rdi, disp := 400} rfl c 7 entry.1.live]
          simp [withPC, withRegs, withFlags, a, b, c, d, base, k, key, baseOffset, offset, Ea.addr,
            Ea.offset, Regs.get, Regs.set, BitVec.add_assoc]) rfl
  have e4 := atStep (s := d) (t := t) ⟨4, by decide⟩ (img d rfl rfl) entry.1.live rfl (bodyAway entry _)
      (o := readAt k.entry 24 7 (offset k.space takenOffset) 8)
      (by change observe ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 408}), 7⟩ d.cpu = _
          simp [observe, readAt, d, c, b, a, withPC, withRegs, withFlags, k, key, takenOffset,
            offset, Ea.addr, Ea.offset, Regs.get])
      (by change X86.step ⟨.mov .q (.reg .r9) (.mem {base := some .rdi, disp := 408}), 7⟩ d.cpu = _
          rw [stepLoadQ .r9 {base := some .rdi, disp := 408} rfl d 7 entry.1.live]
          simp [withPC, withRegs, withFlags, a, b, c, d, t, taken, k, key, takenOffset, offset, Ea.addr,
            Ea.offset, Regs.get, Regs.set, BitVec.add_assoc]) rfl
  refine ⟨t, chainAppend e0 (chainAppend e1 (chainAppend e2 (chainAppend e3 e4))), rfl, ?_, ?_, rfl, rfl⟩
  · simp [t, d, c, b, a, withPC, withRegs, withFlags, count, base, taken, k, key, readWordLayout]
  · simp [t, d, c, b, a, withPC, withRegs, withFlags, count, k, key, readWordLayout]

end Quic.CrxCompact.X86_64
