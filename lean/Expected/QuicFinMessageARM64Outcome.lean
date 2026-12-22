import Expected.QuicFinMessageARM64Supply

namespace Quic.FinMessage.ARM64
open Arm64 Quic.Baseline
open Quic.HeapFree.Registered (Event)

def Exit (base : Address) (s t : State) : Prop :=
  t.sp = s.sp ∧ t.pc = reg s 30 ∧ t.status = .Running ∧ reg t 0 = reg s 0+36 ∧
  (∀ r : Fin 11, reg t (BitVec.ofNat 5 (19+r.val)) = reg s (BitVec.ofNat 5 (19+r.val))) ∧
  Post (bottom s) 1888 (pointers base s) (count s) s.mem.read8 t.mem.read8

structure Trace where
  initial : List Event
  mac : Quic.FinishedMac.ARM64.Trace
  final : List Event

def Run (os : OS) (base delta : Address) (s : State) (log : Trace) : Prop :=
  ∃ a b out, Path base s log.initial a ∧ log.initial.length = 17 ∧
    Quic.FinishedMac.ARM64.Entry os (macPC base) a ∧
    Quic.FinishedMac.ARM64.RunTo os (macPC base) delta a b log.mac ∧
    Path base b log.final out ∧ log.final.length = 8 ∧ Exit base s out

def EqualAt (os : OS) (base delta : Address) : Prop :=
  ∀ s t, Entry os base s ∧ Supply os base delta s → Entry os base t ∧ Supply os base delta t →
    Public s t → ∃ log, Run os base delta s log ∧ Run os base delta t log

end Quic.FinMessage.ARM64
