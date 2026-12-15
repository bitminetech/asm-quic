import Expected.QuicSlotX86Continuation
import Proofs.QuicRd8X86_64

namespace Quic.Slot.X86_64
open X86 Quic.Put24.Contract
open Quic.Rd8.X86_64 (allOnes ret)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 8192

private def bytes : List UInt8 :=
  [0x48, 0x83, 0xc4, 0x08, 0xc3]
private def restore : Instr := ⟨.bin .add .q (.reg .rsp) (.imm 8), 4⟩
private def returnOp : Instr := ⟨.ret, 1⟩

private theorem atSite {base : Word} {s t u : Cpu} {events} {i : Instr}
    (off : Nat) (small : off < 5)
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

private def restored (s : Cpu) : Cpu :=
  {s with
    regs := {s.regs with rsp := s.regs.rsp + 8}
    flags := Flags.add .q s.regs.rsp 8 s.flags, rip := s.rip + 4}
private def returned (s : Cpu) : Cpu :=
  {s with regs := {s.regs with rsp := s.regs.rsp + 8}, rip := s.mem.readSize .q s.regs.rsp}

private theorem doRestore (s : Cpu) (h : s.ms = none) : step restore s = restored s := by
  simp [restore, restored, step, Cpu.stopped, h, Op.lockIllegal, wellFormed2, Operand.isMem,
    Cpu.readOperand, Cpu.getReg, Cpu.writeOperand, Cpu.setReg, Cpu.setRip, Cpu.setFlags,
    Regs.get, Regs.set, Value.trunc, Value.writeView, Size.mask, allOnes, Flags.addResult]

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
  have image := loadedBytes profile entry
  have p0 : s.rip = base := entry.pc
  let trace := [observe s restore, observe (restored s) returnOp]
  refine ⟨trace, returned (restored s), ?_, ?_, rfl, rfl, entry.live, rfl, rfl, ?_⟩
  · refine atSite 0 (by decide) image (by simpa using p0) entry.live rfl (doRestore s entry.live) ?_
    have pc : (restored s).rip = base + 4 := by simp [restored, p0]
    exact atSite 4 (by decide) image pc entry.live rfl (ret (restored s) entry.live entry.returnPC)
      (.done (returned (restored s)))
  · simp [trace, observe, restore, returnOp, p0, restored, base]
  · intro r hr
    cases r <;> simp_all [returned, restored, Regs.get]

end Quic.Slot.X86_64
