import Requirements.QuicV2ARM64Reject

namespace Quic.V2.ARM64
open Arm64

def frameBase (s : State) : Word := s.sp - 144

def saveOrder : List (BitVec 5 × Word) :=
  [(29, 0), (30, 8), (19, 16), (20, 24), (21, 32), (22, 40),
    (23, 48), (24, 56), (25, 64), (26, 72), (27, 80), (28, 88)]

def frameMemory (s : State) : Memory :=
  saveOrder.foldl
    (fun m (reg, offset) => m.write64 (frameBase s + offset) (s.readReg64 (.gpr reg))) s.mem

structure PrologueEntry (base : Word) (s : State) : Prop where
  pc : s.pc = base
  running : s.status = .Running
  aligned : s.spAligned = true
  image : ∀ i : Fin words.length,
    let p := base + BitVec.ofNat 64 (4 * i.val)
    p.toNat % 4 = 0 ∧ s.mem.canExec p 4 = true ∧ s.mem.read32 p = words[i.val]
  write : ∀ r off, (r, off) ∈ savedRegisters → s.mem.canWrite (frameBase s + off) 8 = true
  separate : Quic.Vget.Apart base (4 * words.length) (frameBase s) 96

def prologueTrace (base : Word) (s : State) : List Quic.Vget.TraceEvent :=
  [(base, none, some (frameBase s, 16)), (base + 4, none, none),
    (base + 8, none, some (frameBase s + 16, 16)),
    (base + 12, none, some (frameBase s + 32, 16)),
    (base + 16, none, some (frameBase s + 48, 16)),
    (base + 20, none, some (frameBase s + 64, 16)),
    (base + 24, none, some (frameBase s + 80, 16))]

def PrologueExpected : Prop :=
  ∀ (base : Word) (s : State), PrologueEntry base s →
    ∃ t, platform t = platform s ∧ FetchedReturn (program base) s (prologueTrace base s) t ∧
      t.pc = base + 28 ∧ t.status = .Running ∧ t.sp = frameBase s ∧
      t.readReg64 (.gpr 29) = frameBase s ∧ t.mem = frameMemory s ∧
      (∀ r, r ≠ 29 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r))

end Quic.V2.ARM64
