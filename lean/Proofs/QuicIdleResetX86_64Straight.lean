import Proofs.QuicIdleResetX86_64Select

namespace Quic.IdleReset.X86_64

open X86
open Quic.PTOPeriodUncapped (Event)
open Quic.PTOPeriodUncapped.X86_64 (address)

set_option maxRecDepth 5000
set_option maxHeartbeats 2000000

theorem fetchedLoad (base : Word) (s : Cpu) (dst ptr : GPR) (disp : Int) (n pc : Nat)
    (live : s.ms = none) (ip : s.rip = address base pc)
    (image : memoryImage base s.mem = byteImage)
    (dec : decode (byteImage.drop pc) =
      some ⟨.mov .q (.reg dst) (.mem {base := some ptr, disp}), n⟩)
    (bound : pc < 2^64) :
    Fetched base s [(address base pc, some (s.regs.get ptr + (↑disp : Word), 8), none)]
      (move s dst (s.mem.readSize .q (s.regs.get ptr + (↑disp : Word))) (address base (pc+n))) := by
  refine fetched base pc s _ ⟨.mov .q (.reg dst) (.mem {base := some ptr, disp}), n⟩ _
    image live ip dec bound ?_ ?_
  · simp [observe, Quic.PTOPeriodUncapped.X86_64.observe, Ea.addr, Ea.offset, ip]
  · rw [loadWord s dst ptr disp n live, ip, sumAddr]

theorem fetchedStore (base : Word) (s : Cpu) (ptr src : GPR) (disp : Int) (n pc : Nat)
    (live : s.ms = none) (ip : s.rip = address base pc)
    (image : memoryImage base s.mem = byteImage)
    (dec : decode (byteImage.drop pc) =
      some ⟨.mov .q (.mem {base := some ptr, disp}) (.reg src), n⟩)
    (bound : pc < 2^64) :
    Fetched base s [(address base pc, none, some (s.regs.get ptr + (↑disp : Word), 8))]
      {s with
        mem := s.mem.writeSize .q (s.regs.get ptr + (↑disp : Word)) (s.regs.get src)
        rip := address base (pc+n)} := by
  refine fetched base pc s _ ⟨.mov .q (.mem {base := some ptr, disp}) (.reg src), n⟩ _
    image live ip dec bound ?_ ?_
  · simp [observe, Quic.PTOPeriodUncapped.X86_64.observe, Ea.addr, Ea.offset, ip]
  · rw [storeStep s _ _ ptr disp n live (Or.inr ⟨src, rfl, rfl⟩), ip, sumAddr]

theorem fetchedImmediate (base : Word) (s : Cpu) (dst : GPR) (value : Word) (n pc : Nat)
    (live : s.ms = none) (ip : s.rip = address base pc)
    (image : memoryImage base s.mem = byteImage)
    (dec : decode (byteImage.drop pc) = some ⟨.mov .q (.reg dst) (.imm value), n⟩)
    (bound : pc < 2^64) :
    Fetched base s [plain base pc] (move s dst value (address base (pc+n))) := by
  refine fetched base pc s _ ⟨.mov .q (.reg dst) (.imm value), n⟩ _ image live ip dec bound ?_ ?_
  · change (s.rip, none, none) = _
    rw [ip]
    rfl
  · rw [immediateMove s dst value n live, ip, sumAddr]

theorem fetchedTest (base : Word) (s : Cpu) (r : GPR) (pc : Nat)
    (live : s.ms = none) (ip : s.rip = address base pc)
    (image : memoryImage base s.mem = byteImage)
    (dec : decode (byteImage.drop pc) = some ⟨.bin .test .q (.reg r) (.reg r), 3⟩)
    (bound : pc < 2^64) :
    Fetched base s [plain base pc] ((tested s r).setRip (address base (pc+3))) := by
  refine fetched base pc s _ ⟨.bin .test .q (.reg r) (.reg r), 3⟩ _ image live ip dec bound ?_ ?_
  · change (s.rip, none, none) = _
    rw [ip]
    rfl
  · rw [testReg s r live]
    exact congrArg (tested s r).setRip (by rw [ip, sumAddr])

theorem fetchedJump (base : Word) (s : Cpu) (cc : Cc) (disp : Int) (pc dest : Nat)
    (live : s.ms = none) (ip : s.rip = address base pc)
    (image : memoryImage base s.mem = byteImage)
    (dec : decode (byteImage.drop pc) = some ⟨.jcc cc disp, 2⟩)
    (bound : pc < 2^64) (destEq : address base pc + 2#64 + (↑disp : Word) = address base dest)
    (can : canonical (address base dest) = true) :
    Fetched base s [plain base pc]
      (s.setRip (address base (if Cc.eval cc s.flags then dest else pc+2))) := by
  refine fetched base pc s _ ⟨.jcc cc disp, 2⟩ _ image live ip dec bound ?_ ?_
  · change (s.rip, none, none) = _
    rw [ip]
    rfl
  · cases h : Cc.eval cc s.flags
    · simp only [Bool.false_eq_true, if_false]
      exact (jumpSkip s cc disp live h).trans (congrArg s.setRip (by rw [ip, sumAddr]))
    · simp only [if_true]
      have pcEq : s.rip + 2#64 + (↑disp : Word) = address base dest := by rw [ip, destEq]
      exact (jumpTake s cc disp live h (pcEq.symm ▸ can)).trans (congrArg s.setRip pcEq)

end Quic.IdleReset.X86_64
