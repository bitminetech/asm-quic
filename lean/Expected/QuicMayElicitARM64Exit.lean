import Expected.QuicMayElicitARM64Frame

namespace Quic.MayElicit.ARM64Frame

open Arm64

def exitInsts : List Instr :=
  [.ldr .W64 .X64 false (.gpr 10) (.Offset .sp 56),
   .logicalShift .W64 .AND (.gpr 9) (.gpr 9) (.gpr 10) .LSL 0,
   .str .X64 (.gpr 9) (.Offset (.gpr 4) 0),
   .moveWide .W64 .MOVZ .x0 0 0,
   .ldp .W64 false (.gpr 29) .lr (.PostIndex .sp 64),
   .ret .lr]

def exitWord (s : State) : Word := reg s 9 &&& s.mem.read64 (s.sp + 56)
def exitMemory (s : State) : Memory := s.mem.write64 (reg s 4) (exitWord s)

structure ExitEntry (base : Word) (s : State) : Prop where
  pc : s.pc = base + 128
  running : s.status = .Running
  aligned : s.spAligned = true
  ringReadable : s.mem.canRead (s.sp + 56) 8 = true
  frameReadable : s.mem.canRead s.sp 8 = true
  returnReadable : s.mem.canRead (s.sp + 8) 8 = true
  outputWritable : s.mem.canWrite (reg s 4) 8 = true
  frameSeparate : ∀ i j, i < 8 → j < 16 →
    reg s 4 + BitVec.ofNat 64 i ≠ s.sp + BitVec.ofNat 64 j
  codeSeparate : ∀ i j, i < 8 → j < 24 →
    reg s 4 + BitVec.ofNat 64 i ≠ base + 128 + BitVec.ofNat 64 j
  image : ∀ i : Fin 6,
    let pc := base + 128 + BitVec.ofNat 64 (4 * i.val)
    pc.toNat % 4 = 0 ∧ s.mem.canExec pc 4 = true ∧ s.mem.read32 pc = words[32 + i.val]!

def ExitExpected : Prop :=
  ∀ base s, ExitEntry base s →
    ∃ t, Quic.RingFree.ARM64.CountedSteps (program base) 6 s t ∧
      t.status = .Running ∧ t.mem = exitMemory s ∧ t.sp = s.sp + 64 ∧
      reg t 29 = s.mem.read64 s.sp ∧ reg t 30 = s.mem.read64 (s.sp + 8) ∧
      reg t 0 = 0 ∧ t.pc = s.mem.read64 (s.sp + 8) ∧ abi t = abi s

end Quic.MayElicit.ARM64Frame
