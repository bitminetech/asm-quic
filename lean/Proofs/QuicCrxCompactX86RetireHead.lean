import Proofs.QuicCrxCompactX86ShiftLoop

namespace Quic.CrxCompact.X86_64

open X86 Quic.Baseline
open Quic.Put24.Contract (Load)

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000
set_option linter.unusedSimpArgs false

private theorem qMask (v : Val) : v &&& 18446744073709551615#64 = v := BitVec.and_allOnes

def retireTestTrace (base space : Word) : List Observation :=
  [readAt base 262 8 (offset (slotAt space 0) 8) 8, idle base 270 2]

theorem retireTest {os : OS} {l : Load os.profile} {s u : State}
    (entry : Entered (machine os) l s) (live : u.cpu.ms = none)
    (image : Image l.actualEntry u) (pc : u.cpu.rip = offset l.actualEntry 262) :
    let p := offset (slotAt u.cpu.regs.rdi 0) 8
    ∃ t, Chain ((machine os).step l) u (retireTestTrace l.actualEntry u.cpu.regs.rdi) t ∧
      t.cpu.rip = offset l.actualEntry (if word u.cpu.mem.read p = 0#64 then 272 else 330) ∧
      t.cpu.regs = u.cpu.regs ∧ t.cpu.mem = u.cpu.mem ∧ t.cpu.ms = none ∧ frame u t := by
  dsimp only
  let base := l.actualEntry
  let p := offset (slotAt u.cpu.regs.rdi 0) 8
  let ea : Ea := {base := some .rdi, disp := 432}
  let value := u.cpu.mem.readSize .q p
  let a := withPC (withFlags u (Flags.sub .q value 0 u.cpu.flags)) (offset base 270)
  let t := withPC a (offset base (if value = 0#64 then 272 else 330))
  have addr : ea.addr u.cpu (offset u.cpu.rip 8) = p := by
    simp [ea, Ea.addr, Ea.offset, Regs.get, p, slotAt, offsetAdd, rangesOffset, offset, BitVec.add_assoc]
  have stepA : X86.step rows[63].2.2 u.cpu = a.cpu := by
    change X86.step ⟨.bin .cmp .q (.mem ea) (.imm 0), 8⟩ u.cpu = a.cpu
    have addr' : ea.addr u.cpu (u.cpu.rip + 8#64) = p := addr
    simp [X86.step, Cpu.stopped, live, Op.lockIllegal, Operand.locked, Operand.isMem, wellFormed2,
      Cpu.readOperand, Cpu.readMem, Cpu.setFlags, Cpu.setRip, Value.trunc, Size.mask, qMask,
      ea, a, value, withPC, withFlags, addr', pc, base, p, slotAt, rangesOffset, offset,
      Ea.offset, Regs.get, BitVec.add_assoc]
  have e0 := atStep (base := base) (stop := resume l) (s := u) (t := a) ⟨63, by decide⟩ image live
    pc (bodyAway entry _) (o := readAt base 262 8 p 8)
    (by change observe ⟨.bin .cmp .q (.mem ea) (.imm 0), 8⟩ u.cpu = _
        simp only [observe, readAt, addr]; rw [pc]) stepA rfl
  have cond : Cc.eval .ne a.cpu.flags = decide (value ≠ 0#64) := by
    have eq := cmpEqual value 0 u.cpu.flags
    change (Flags.sub .q value 0 u.cpu.flags).zf = _ at eq
    change (!(Flags.sub .q value 0 u.cpu.flags).zf) = _
    rw [eq]
    simp
  have endpoint : offset a.cpu.rip 2 + 58 = offset base 330 := branchTarget base 270 2 58 330 rfl
  have e1 := atStep (base := base) (stop := resume l) (s := a) (t := t) ⟨64, by decide⟩ image live
    rfl (bodyAway entry _) (o := idle base 270 2) rfl
    (by change X86.step ⟨.jcc .ne 58, 2⟩ a.cpu = _
        rw [stepBranch .ne 58 a 2 live (fun _ => endpoint ▸ entry.1.canonicalCode 330 (by decide)),
          cond, endpoint]
        by_cases zero : value = 0#64 <;> simp [zero, t, a, withPC, offsetAdd]) rfl
  refine ⟨t, chainAppend e0 e1, ?_, rfl, rfl, live, ?_, ?_, rfl⟩
  · change offset base (if value = 0#64 then 272 else 330) = _
    rw [readWordLayout]
  · dsimp only [t, a, withPC, withFlags]
  · simp [t, a, withPC, withFlags, Flags.sub, Flags.fromResult]

theorem decOnly {os : OS} {l : Load os.profile} {s u : State}
    (entry : Entered (machine os) l s) (live : u.cpu.ms = none) (image : Image l.actualEntry u)
    (j : Fin rows.length) (r : GPR) (n : Nat) (scratch : Scratch r)
    (row : rows[j].2.2 = ⟨.un .dec .q (.reg r), n⟩)
    (pc : u.cpu.rip = offset l.actualEntry rows[j].1) :
    ∃ t, Chain ((machine os).step l) u [idle l.actualEntry rows[j].1 n] t ∧
      t.cpu.rip = offset l.actualEntry (rows[j].1+n) ∧
      t.cpu.regs = u.cpu.regs.set r (u.cpu.regs.get r - 1) ∧
      t.cpu.mem = u.cpu.mem ∧ t.cpu.ms = none ∧ frame u t := by
  let t := decremented u r n
  refine ⟨t, ?_, ?_, rfl, rfl, live, ?_, ?_, rfl⟩
  · exact atStep j image live pc (bodyAway entry _) (by rw [row]; simp [observe, idle, pc])
      (by rw [row]; exact stepDecQ u r n live) rfl
  · change offset u.cpu.rip n = _
    rw [pc, offsetAdd]
  · rcases scratch with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      dsimp only [t, decremented, withPC, withRegs, withFlags, Regs.set]
  · simp [t, decremented, withPC, withFlags, withRegs, Flags.dec, Flags.sub, Flags.fromResult]

def retireCountTrace (base space : Word) : List Observation :=
  [idle base 272 3, writeAt base 275 7 (offset space countOffset) 8, idle base 282 7]

theorem retireCount {os : OS} {l : Load os.profile} {s u : State}
    (entry : Entered (machine os) l s) (live : u.cpu.ms = none)
    (image : Image l.actualEntry u) (pc : u.cpu.rip = offset l.actualEntry 272)
    (space : u.cpu.regs.rdi = (key l s).space) :
    let p := (key l s).space
    ∃ t, Chain ((machine os).step l) u (retireCountTrace l.actualEntry p) t ∧
      t.cpu.rip = offset l.actualEntry 289 ∧
      t.cpu.regs = {u.cpu.regs with r8 := u.cpu.regs.r8 - 1, r10 := slotAt p 0} ∧
      t.cpu.mem.read = encodeWord u.cpu.mem.read (offset p countOffset) (u.cpu.regs.r8 - 1) ∧
      t.cpu.ms = none ∧ Image l.actualEntry t ∧ frame u t := by
  dsimp only
  let p := (key l s).space
  obtain ⟨a, arun, apc, aregs, amem, alive, aframe⟩ :=
    decOnly entry live image ⟨65, by decide⟩ .r8 3 (by unfold Scratch; decide) rfl pc
  have addr : ({base := some .rdi, disp := 416} : Ea).addr a.cpu (offset a.cpu.rip 7) =
      offset p countOffset := by
    simp [Ea.addr, Ea.offset, Regs.get, Regs.set, aregs, space, p, countOffset, offset]
  obtain ⟨b, brun, bpc, bregs, bmem, blive, bimage, bframe⟩ :=
    storingQ entry alive (frameImage image amem aframe) ⟨66, by decide⟩ {base := some .rdi, disp := 416}
      (.reg .r8) 7 rfl rfl apc (offset p countOffset) addr (spaceWordImageApart entry countOffset (by decide))
  obtain ⟨t, trun, tpc, tregs, tmem, tlive, tframe⟩ :=
    leaRanges entry blive bimage ⟨67, by decide⟩ rfl bpc
  refine ⟨t, chainAppend arun (chainAppend brun trun), tpc, ?_, ?_, tlive,
    frameImage bimage tmem tframe, frameTrans aframe (frameTrans bframe tframe)⟩
  · rw [tregs, bregs, aregs]
    simp [Regs.get, Regs.set, slotAt, p, space]
  · rw [tmem, bmem, amem]
    simp [Source.read, aregs, Regs.get, Regs.set]
    rfl

end Quic.CrxCompact.X86_64
