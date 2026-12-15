import Requirements.QuicV2ARM64Dispatch

namespace Quic.V2.ARM64
open Arm64

def secondRemaining (s : State) : Word := s.readReg64 (.gpr 1) - s.readReg64 (.gpr 0)

def boundedCount (s : State) : Word :=
  if (secondRemaining s).toNat ≤ 8 then secondRemaining s else 8

structure StageEntry (base : Word) (s : State) : Prop where
  pc : s.pc = base + 76
  running : s.status = .Running
  stackAligned : s.spAligned = true
  nonempty : (s.readReg64 (.gpr 0)).toNat < (s.readReg64 (.gpr 1)).toNat
  image : ∀ i : Fin words.length,
    let p := base + BitVec.ofNat 64 (4 * i.val)
    p.toNat % 4 = 0 ∧ s.mem.canExec p 4 = true ∧ s.mem.read32 p = words[i.val]
  cursorWrite : s.mem.canWrite (s.sp + 128) 8 = true
  countWrite : s.mem.canWrite (s.sp + 104) 8 = true
  cursorSeparate : Quic.Vget.Apart base (4 * words.length) (s.sp + 128) 8
  countSeparate : Quic.Vget.Apart base (4 * words.length) (s.sp + 104) 8

def stageTrace (base : Word) (s : State) : List Quic.Vget.TraceEvent :=
  [(base + 76, none, some (s.sp + 128, 8)), (base + 80, none, none),
   (base + 84, none, none), (base + 88, none, none), (base + 92, none, none),
   (base + 96, none, some (s.sp + 104, 8)), (base + 100, none, none),
   (base + 104, none, none)]

def stageMemory (s : State) : Memory :=
  (s.mem.write64 (s.sp + 128) (copySource s)).write64 (s.sp + 104) (boundedCount s)

def StageExpected : Prop :=
  ∀ (base : Word) (s : State), StageEntry base s →
    ∃ t, platform t = platform s ∧ FetchedReturn (program base) s (stageTrace base s) t ∧
      t.pc = base + 108 ∧ t.status = .Running ∧ t.sp = s.sp ∧ t.mem = stageMemory s ∧
      copySource t = copySource s ∧ copyDestination t = s.sp + 96 ∧
      copyCount t = boundedCount s ∧ copyIndex t = 0 ∧
      0 < (copyCount t).toNat ∧ (copyCount t).toNat ≤ 8 ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → t.readReg64 (.gpr r) = s.readReg64 (.gpr r))

end Quic.V2.ARM64
