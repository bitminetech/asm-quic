import Requirements.QuicV2ARM64Dispatch

namespace Quic.V2.ARM64
open Arm64

def emptyTrace (base sp : Word) : List Quic.Vget.TraceEvent :=
  [(base + 164, none, none), (base + 168, none, none),
    (base + 172, none, none), (base + 196, none, none)] ++ epilogueTrace base sp

def EmptyExpected : Prop :=
  ∀ (base : Word) (s : State), RejectEntry base s →
    s.pc = base + 164 →
    ∃ t, platform t = platform s ∧ FetchedReturn (program base) s (emptyTrace base s.sp) t ∧ Returned s t 2

end Quic.V2.ARM64
