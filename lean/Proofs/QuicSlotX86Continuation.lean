import Expected.QuicSlotX86Continuation
import Proofs.QuicRd8X86_64

namespace Quic.Slot.X86_64
open X86 Quic.Put24.Contract
open Quic.Rd8.X86_64 (allOnes ret)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192

private def bytes : List UInt8 :=
  [0x48, 0x8b, 0x44, 0x24, 0x10, 0x48, 0x85, 0xc0, 0x74, 0x03,
    0x4c, 0x01, 0xf8, 0x48, 0x83, 0xc4, 0x18, 0xc3]

private def mov : Instr := ⟨.mov .q (.reg .rax) (.mem {base := some .rsp, disp := 16}), 5⟩
private def test : Instr := ⟨.bin .test .q (.reg .rax) (.reg .rax), 3⟩
private def skip : Instr := ⟨.jcc .e 3, 2⟩
private def add : Instr := ⟨.bin .add .q (.reg .rax) (.reg .r15), 3⟩
private def restore : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 24), 4⟩
private def returnOp : Instr := ⟨.ret, 1⟩

private theorem atSite {base : Word} {s t u : Cpu} {events} {i : Instr}
    (off : Nat) (small : off < 18)
    (image : continuationImage base s.mem = bytes) (pc : s.rip = base + BitVec.ofNat 64 off)
    (live : s.ms = none) (decoded : decodeContinuation (bytes.drop off) = some i)
    (next : step i s = t) (tail : Continued base t events u) :
    Continued base s (observe s i :: events) u := by
  apply Continued.next live
  · unfold fetchContinuation
    rw [image, pc, BitVec.add_comm base, BitVec.add_sub_cancel]
    simpa [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show off < 2 ^ 64 by omega)] using decoded
  · rw [next]
    exact tail

private def offset (s : Cpu) : Word := s.mem.readSize .q (s.regs.rsp + 16)
private def loaded (s : Cpu) : Cpu := {s with regs := {s.regs with rax := offset s}, rip := s.rip + 5}
private def tested (s : Cpu) : Cpu :=
  let (af, next) := s.undefBit
  {next with flags := Flags.logic .q s.regs.rax af s.flags, rip := s.rip + 3}
private def branched (s : Cpu) : Cpu :=
  {s with rip := if s.regs.rax = 0 then s.rip + 5 else s.rip + 2}
private def adjusted (s : Cpu) : Cpu :=
  {s with
    regs := {s.regs with rax := s.regs.r15 + s.regs.rax}
    flags := Flags.add .q s.regs.rax s.regs.r15 s.flags, rip := s.rip + 3}
private def restored (s : Cpu) : Cpu :=
  {s with
    regs := {s.regs with rsp := s.regs.rsp + 24}
    flags := Flags.add .q s.regs.rsp 24 s.flags, rip := s.rip + 4}
private def returned (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp}

private theorem doLoad (s : Cpu) (h : s.ms = none) : step mov s = loaded s := by
  simp [mov, loaded, offset, step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.readMem, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip,
    Ea.addr, Ea.offset, Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes]

private theorem doTest (s : Cpu) (h : s.ms = none) : step test s = tested s := by
  simp [test, tested, step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.setRip, Cpu.setFlags, Cpu.undefBit, Regs.get,
    Value.trunc, Size.mask, allOnes]

private theorem doBranch (s : Cpu) (h : s.ms = none)
    (flags : s.flags.zf = (s.regs.rax == 0))
    (target : canonical (s.rip + 2 + 3) = true) : step skip s = branched s := by
  change canonical (s.rip + 2#64 + 3#64) = true at target
  have canonicalSkip : canonical (s.rip + 5#64) = true := by simpa [BitVec.add_assoc] using target
  by_cases zero : s.regs.rax = 0#64 <;>
    simp [skip, branched, step, Cpu.stopped, h, Op.lockIllegal, Cpu.setRip, Cpu.setRipChecked,
      Cc.eval, flags, canonicalSkip, zero, BitVec.add_assoc]

private theorem doAdd (s : Cpu) (h : s.ms = none) : step add s = adjusted s := by
  simp [add, adjusted, step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Flags.addResult, BitVec.add_comm]

private theorem doRestore (s : Cpu) (h : s.ms = none) : step restore s = restored s := by
  simp [restore, restored, step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Flags.addResult]

private theorem checkedFlag (s : Cpu) : (tested s).flags.zf = ((tested s).regs.rax == 0) := by
  simp [tested, Cpu.undefBit, Flags.logic, Flags.fromResult, Value.isZero, Value.trunc_q]

private theorem loadedBytes {p} {load : Load p} {site s} (profile : p = .linuxX86 ∨ p = .windowsX86 ∨ p = .macosX86)
    (entry : ContinueEntry load site s) : continuationImage (load.actualCall + 5) s.mem = bytes := by
  rw [entry.loaded]
  rcases profile with rfl | rfl | rfl <;>
    have member := entry.member <;>
    simp only [Registered.incoming, List.mem_cons, List.not_mem_nil, or_false] at member <;>
    rcases member with rfl | rfl <;> rfl

theorem executes_continuation : ContinueMachineExpected := by
  intro p load site s profile entry
  dsimp only
  let base := load.actualCall + 5
  let s1 := loaded s
  let s2 := tested s1
  let s3 := branched s2
  have image := loadedBytes profile entry
  have p0 : s.rip = base := entry.pc
  have p1 : s1.rip = base + 5 := by simp [s1, loaded, p0]
  have p2 : s2.rip = base + 8 := by
    simp only [s2, tested, p1]
    rw [BitVec.add_assoc]
    rfl
  have target : canonical (s2.rip + 2 + 3) = true := by
    rw [p2]
    simp only [BitVec.add_assoc]
    exact entry.skip
  have finish (u : Cpu) (same : u.mem = s.mem) (stack : u.regs.rsp = s.regs.rsp)
      (live : u.ms = none) (pc : u.rip = base + 13) :
      Continued base u [observe u restore, observe (restored u) returnOp] (returned (restored u)) := by
    refine atSite 13 (by decide) (same ▸ image) pc live rfl (doRestore u live) ?_
    have p : (restored u).rip = base + 17 := by
      simp only [restored, pc]
      rw [BitVec.add_assoc]
      rfl
    have target : canonical ((restored u).mem.readSize .q (restored u).regs.rsp) = true := by
      simp only [restored, same, stack]
      exact entry.returnPC
    exact atSite 17 (by decide) (same ▸ image) p live rfl (ret (restored u) live target)
      (.done (returned (restored u)))
  have rax2 : s2.regs.rax = offset s := rfl
  by_cases zero : s.mem.readSize .q (s.regs.rsp + 16#64) = 0#64
  · have p3 : s3.rip = base + 13 := by
      simp only [s3, branched, rax2, offset, zero, ↓reduceIte, p2]
      rw [BitVec.add_assoc]
      erw [if_pos zero]
      rfl
    let trace := [observe s mov, observe s1 test, observe s2 skip, observe s3 restore, observe (restored s3) returnOp]
    refine ⟨trace, returned (restored s3), ?_, ?_, rfl, rfl, entry.live, rfl, ?_, ?_⟩
    · exact atSite 0 (by decide) image (by simpa using p0) entry.live rfl (doLoad s entry.live)
        (atSite 5 (by decide) image p1 entry.live rfl (doTest s1 entry.live)
        (atSite 8 (by decide) image p2 entry.live rfl (doBranch s2 entry.live (checkedFlag s1) target)
        (finish s3 rfl rfl entry.live p3)))
    · simp [trace, observe, mov, test, skip, restore, returnOp, p0, p1, p2, p3, restored, offset, zero,
        Ea.addr, Ea.offset, Regs.get, BitVec.add_assoc, base] <;> rfl
    · simp [returned, restored, s3, branched, s2, tested, s1, loaded, pointer, offset, zero] <;> rw [if_pos zero, zero]
    · intro r hr rs
      cases r <;> simp_all [returned, restored, s3, branched, s2, tested, s1, loaded, Regs.get]
  · have p3 : s3.rip = base + 10 := by
      simp only [s3, branched, rax2, offset, p2, BitVec.add_assoc]
      erw [if_neg zero]
      rfl
    have p4 : (adjusted s3).rip = base + 13 := by
      simp only [adjusted, p3, BitVec.add_assoc]
      rfl
    let trace := [observe s mov, observe s1 test, observe s2 skip, observe s3 add,
      observe (adjusted s3) restore, observe (restored (adjusted s3)) returnOp]
    refine ⟨trace, returned (restored (adjusted s3)), ?_, ?_, rfl, rfl, entry.live, rfl, ?_, ?_⟩
    · exact atSite 0 (by decide) image (by simpa using p0) entry.live rfl (doLoad s entry.live)
        (atSite 5 (by decide) image p1 entry.live rfl (doTest s1 entry.live)
        (atSite 8 (by decide) image p2 entry.live rfl (doBranch s2 entry.live (checkedFlag s1) target)
        (atSite 10 (by decide) image p3 entry.live rfl (doAdd s3 entry.live)
        (finish (adjusted s3) rfl rfl entry.live p4))))
    · simp [trace, observe, mov, test, skip, add, restore, returnOp, p0, p1, p2, p3, p4, restored,
        offset, zero, Ea.addr, Ea.offset, Regs.get, BitVec.add_assoc, base] <;> rfl
    · simp [returned, restored, adjusted, s3, branched, s2, tested, s1, loaded, pointer, offset, zero] <;> exact fun h => (zero h).elim
    · intro r hr rs
      cases r <;> simp_all [returned, restored, adjusted, s3, branched, s2, tested, s1, loaded, Regs.get]

end Quic.Slot.X86_64
