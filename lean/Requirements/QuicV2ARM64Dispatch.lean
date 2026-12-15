import Requirements.QuicV2ARM64Reject
import Requirements.QuicV2ARM64Copy

namespace Quic.V2.ARM64
open Arm64

def firstWidth (s : State) : Word := s.mem.read64 (s.sp + 112)
def firstResult (s : State) : Word := s.mem.read64 (s.sp + 120)
def wireEnd (s : State) : Word := s.readReg64 (.gpr 20)
def secondCursor (s : State) : Word := s.readReg64 (.gpr 19) + firstWidth s

structure DispatchEntry (base : Word) (s : State) : Prop where
  pc : s.pc = base + 52
  running : s.status = .Running
  successful : s.readReg64 (.gpr 0) = 0
  stackAligned : s.spAligned = true
  image : ∀ i : Fin words.length,
    let p := base + BitVec.ofNat 64 (4 * i.val)
    p.toNat % 4 = 0 ∧ s.mem.canExec p 4 = true ∧ s.mem.read32 p = words[i.val]
  width : s.mem.canRead (s.sp + 112) 8 = true
  value : s.mem.canRead (s.sp + 120) 8 = true

def dispatchTrace (base : Word) (s : State) : List Quic.Vget.TraceEvent :=
  [(base + 52, none, none), (base + 56, some (s.sp + 112, 16), none),
   (base + 60, none, none), (base + 64, none, none), (base + 68, none, none),
   (base + 72, none, none)]

def DispatchExpected : Prop :=
  ∀ (base : Word) (s : State), DispatchEntry base s →
    ∃ t, platform t = platform s ∧ FetchedReturn (program base) s (dispatchTrace base s) t ∧
      t.pc = (if (secondCursor s).toNat < (wireEnd s).toNat then base + 76 else base + 164) ∧
      t.status = .Running ∧ t.sp = s.sp ∧ t.mem = s.mem ∧
      t.readReg64 (.gpr 0) = secondCursor s ∧ t.readReg64 (.gpr 1) = wireEnd s ∧
      t.readReg64 (.gpr 22) = firstResult s ∧
      (∀ r : BitVec 5, 19 ≤ r.toNat → r ≠ 22 → t.readReg64 (.gpr r) = s.readReg64 (.gpr r))

end Quic.V2.ARM64
