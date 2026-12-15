import Requirements.QuicV2ARM64Copy

namespace Quic.V2.ARM64
open Arm64

def copyEffect (original : Memory) (src dst : Word) : Nat → Nat → Memory → Memory
  | _, 0, m => m
  | i, remaining + 1, m =>
    copyEffect original src dst (i + 1) remaining
      (m.write8 (dst + BitVec.ofNat 64 i) (original.read8 (src + BitVec.ofNat 64 i)))

def copyEvents (base src dst : Word) : Nat → Nat → List Quic.Vget.TraceEvent
  | _, 0 => []
  | i, remaining + 1 =>
    [(base + 108, some (src + BitVec.ofNat 64 i, 1), none),
     (base + 112, none, some (dst + BitVec.ofNat 64 i, 1)),
     (base + 116, none, none), (base + 120, none, none), (base + 124, none, none)] ++
     copyEvents base src dst (i + 1) remaining

structure CopyLoopEntry (base : Word) (s : State) : Prop where
  atLoop : s.pc = base + 108
  running : s.status = .Running
  bounded : (copyIndex s).toNat < (copyCount s).toNat ∧ (copyCount s).toNat ≤ 8
  image : ∀ i : Fin words.length,
    let p := base + BitVec.ofNat 64 (4 * i.val)
    p.toNat % 4 = 0 ∧ s.mem.canExec p 4 = true ∧ s.mem.read32 p = words[i.val]
  input : ∀ i < (copyCount s).toNat,
    s.mem.canRead (copySource s + BitVec.ofNat 64 i) 1 = true
  staging : ∀ i < (copyCount s).toNat,
    s.mem.canWrite (copyDestination s + BitVec.ofNat 64 i) 1 = true
  apartInput : Quic.Vget.Apart (copySource s) (copyCount s).toNat
    (copyDestination s) (copyCount s).toNat
  apartCode : Quic.Vget.Apart base (4 * words.length) (copyDestination s) (copyCount s).toNat

def CopyLoopExpected : Prop :=
  ∀ (base : Word) (s : State), CopyLoopEntry base s →
    let start := (copyIndex s).toNat
    let count := (copyCount s).toNat
    let src := copySource s
    let dst := copyDestination s
    ∃ t, platform t = platform s ∧ Quic.Vget.ARM64.Fetched (program base) s (copyEvents base src dst start (count - start)) t ∧
      t.pc = base + 128 ∧ t.status = .Running ∧ t.sp = s.sp ∧ copySource t = src ∧
      copyDestination t = dst ∧ copyCount t = copyCount s ∧ copyIndex t = copyCount s ∧
      t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19) ∧
      t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21) ∧
      t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      t.mem = copyEffect s.mem src dst start (count - start) s.mem

end Quic.V2.ARM64
