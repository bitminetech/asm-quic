import Requirements.QuicV2ARM64Publish
import Requirements.QuicV2ARM64Empty

namespace Quic.V2.ARM64
open Arm64

structure PublishReturnEntry (base : Word) (s : State) : Prop extends PublishEntry base s where
  saves : ∀ r off, (r, off) ∈ savedRegisters → s.mem.canRead (s.sp + off) 8 = true
  frameSeparate : Quic.Vget.Apart s.sp 96 (targetOutput s) 24

def PublishReturnExpected : Prop :=
  ∀ (base : Word) (s : State), PublishReturnEntry base s →
    ∃ t, platform t = platform s ∧ FetchedReturn (program base) s (publishTrace base s ++ epilogueTrace base s.sp) t ∧
      t.pc = s.mem.read64 (s.sp + 8) ∧ t.status = .Running ∧ t.mem = publishMemory s ∧
      t.sp = s.sp + 144 ∧ t.readReg64 (.gpr 0) = 0 ∧
      (∀ r off, (r, off) ∈ savedRegisters → t.readReg64 (.gpr r) = s.mem.read64 (s.sp + off))

def DispatchEmptyExpected : Prop :=
  ∀ (base : Word) (s : State), DispatchEntry base s →
    (wireEnd s).toNat ≤ (secondCursor s).toNat →
    (∀ r off, (r, off) ∈ savedRegisters → s.mem.canRead (s.sp + off) 8 = true) →
    ∃ t, platform t = platform s ∧ FetchedReturn (program base) s (dispatchTrace base s ++ emptyTrace base s.sp) t ∧
      Returned s t 2

end Quic.V2.ARM64
