import Requirements.QuicRingFreeARM64Equal

namespace Quic.MayElicit.ARM64Frame

open Arm64

abbrev Word := BitVec 64

/-- SP, FP and LR are tracked separately at the call and return.
Keep the reserved platform register, the other nonvolatile integer
registers, and the complete vector and system state. -/
def abi (s : State) :=
  ([s.regs.read 18, s.regs.read 19, s.regs.read 20, s.regs.read 21,
    s.regs.read 22, s.regs.read 23, s.regs.read 24, s.regs.read 25,
    s.regs.read 26, s.regs.read 27, s.regs.read 28],
   { Quic.RingFree.ARM64.ambient s with sp := 0 })

def words : List (BitVec 32) :=
  [0xa9bc7bfd, 0x910003fd, 0xa90107e0, 0xa9020fe2, 0xf9001be4, 0x9100e3e1,
   0x97ffe8de, 0xa94107e0, 0xa9420fe2, 0xf9401be4, 0xa9402829, 0xf940004b,
   0xf940006c, 0xf100195f, 0x9a9f27ea, 0xf100019f, 0x9a9f17ec, 0xaa0c014a,
   0xf27f013f, 0x9a9f07e9, 0xf27d017f, 0x9a9f07eb, 0xaa0b0129, 0xf944580b,
   0xf9445c0c, 0xb112c16b, 0x9a9f27ed, 0xeb0c017f, 0x9a9f87eb, 0x8a0d016b,
   0xaa0b0129, 0x8a0a0129, 0xf9401fea, 0x8a0a0129, 0xf9000089, 0xd2800000,
   0xa8c47bfd, 0xd65f03c0]

def program (base : Word) : Program := Program.ofWords base words

def insts : List Instr :=
  [.stp .W64 (.gpr 29) .lr (.PreIndex .sp (-64)),
   .addSubImm .W64 .ADD (.gpr 29) .sp 0 false,
   .stp .W64 .x0 .x1 (.Offset .sp 16),
   .stp .W64 (.gpr 2) (.gpr 3) (.Offset .sp 32),
   .str .X64 (.gpr 4) (.Offset .sp 48),
   .addSubImm .W64 .ADD .x1 .sp 56 false,
   .bl (-0x5c88)]

def frameBase (s : State) : Word := s.sp - 64

def reg (s : State) (n : BitVec 5) : Word := s.readReg64 (.gpr n)

def spills (s : State) : List (Word × Word) :=
  [(frameBase s, reg s 29), (frameBase s + 8, reg s 30), (frameBase s + 16, reg s 0),
   (frameBase s + 24, reg s 1), (frameBase s + 32, reg s 2), (frameBase s + 40, reg s 3),
   (frameBase s + 48, reg s 4)]

def memAt (s : State) (count : Nat) : Memory :=
  ((spills s).take count).foldl (fun m (a, v) => m.write64 a v) s.mem

def Prefix (base : Word) (s : State) : Prop :=
  s.pc = base ∧ s.status = .Running ∧ s.spAligned = true ∧
  (∀ n : Fin 7, s.mem.canWrite (frameBase s + BitVec.ofNat 64 (8 * n.val)) 8 = true) ∧
  (∀ n : Fin 8, ∀ i : Fin 7,
    (program base).fetchMem (memAt s n.val) (base + BitVec.ofNat 64 (4 * i.val)) = some insts[i.val]!)

/-- Incoming ABI and unmodified executable prefix. The frame spans 64 bytes
    below entry SP, and all frame bytes are separate from the instruction
    footprint. Explicit byte separation also excludes any virtual alias. -/
structure Entry (base : Word) (s : State) : Prop where
  pc : s.pc = base
  running : s.status = .Running
  aligned : s.spAligned = true
  writable : ∀ n : Fin 7, s.mem.canWrite (frameBase s + BitVec.ofNat 64 (8 * n.val)) 8 = true
  image : ∀ i : Fin 7,
    let pc := base + BitVec.ofNat 64 (4 * i.val)
    pc.toNat % 4 = 0 ∧ s.mem.canExec pc 4 = true ∧ s.mem.read32 pc = words[i.val]!
  separated : ∀ i j, i < 56 → j < 28 →
    frameBase s + BitVec.ofNat 64 i ≠ base + BitVec.ofNat 64 j

def PrefixExpected : Prop :=
  ∀ base s, Entry base s →
    ∃ t, Quic.RingFree.ARM64.CountedSteps (program base) 7 s t ∧
      t.mem = memAt s 7 ∧ t.status = .Running ∧ t.sp = frameBase s ∧
      reg t 0 = reg s 0 ∧ reg t 1 = frameBase s + 56 ∧
      reg t 29 = frameBase s ∧ reg t 30 = base + 28 ∧ t.pc = base - 0x5c70 ∧ abi t = abi s

end Quic.MayElicit.ARM64Frame
