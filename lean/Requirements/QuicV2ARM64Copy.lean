import Models.QuicV2ARM64

namespace Quic.V2.ARM64
open Arm64

def copySource (s : State) : Word := s.readReg64 (.gpr 0)
def copyDestination (s : State) : Word := s.readReg64 (.gpr 4)
def copyIndex (s : State) : Word := s.readReg64 (.gpr 5)
def copyCount (s : State) : Word := s.readReg64 (.gpr 3)

def copyRead (s : State) : Word := copySource s + copyIndex s
def copyWrite (s : State) : Word := copyDestination s + copyIndex s

structure CopyEntry (base : Word) (s : State) : Prop where
  pc : s.pc = base + 108
  running : s.status = .Running
  bounded : (copyIndex s).toNat < (copyCount s).toNat ∧ (copyCount s).toNat ≤ 8
  permittedLoad : s.mem.canRead (copyRead s) 1 = true
  permittedStore : s.mem.canWrite (copyWrite s) 1 = true
  image : ∀ i : Fin words.length,
    let p := base + BitVec.ofNat 64 (4 * i.val)
    p.toNat % 4 = 0 ∧ s.mem.canExec p 4 = true ∧ s.mem.read32 p = words[i.val]
  separate : ∀ i < 4 * words.length, base + BitVec.ofNat 64 i ≠ copyWrite s

def copyTrace (base : Word) (s : State) : List Quic.Vget.TraceEvent :=
  [(base + 108, some (copyRead s, 1), none), (base + 112, none, some (copyWrite s, 1)),
   (base + 116, none, none), (base + 120, none, none), (base + 124, none, none)]

def CopyIterationExpected : Prop :=
  ∀ (base : Word) (s : State), CopyEntry base s →
    ∃ t, platform t = platform s ∧ Quic.Vget.ARM64.Fetched (program base) s (copyTrace base s) t ∧
      t.status = .Running ∧ t.sp = s.sp ∧ copySource t = copySource s ∧
      copyDestination t = copyDestination s ∧ copyCount t = copyCount s ∧
      copyIndex t = copyIndex s + 1 ∧ t.mem = s.mem.write8 (copyWrite s) (s.mem.read8 (copyRead s)) ∧
      t.readReg64 (.gpr 19) = s.readReg64 (.gpr 19) ∧
      t.readReg64 (.gpr 21) = s.readReg64 (.gpr 21) ∧
      t.readReg64 (.gpr 22) = s.readReg64 (.gpr 22) ∧
      t.pc = if (copyIndex s).toNat + 1 < (copyCount s).toNat then base + 108 else base + 128

end Quic.V2.ARM64
