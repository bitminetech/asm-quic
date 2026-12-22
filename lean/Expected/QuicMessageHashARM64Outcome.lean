import Expected.QuicMessageHashARM64Invoke
namespace Quic.MessageHash.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.MessageHash.Registered

set_option maxRecDepth 20000
set_option maxHeartbeats 1500000
variable {base delta a p : Address} {s t u : State}


structure Trace where
  prefixEvents : List Event
  beforeHash : List Observation
  sha : List Crypto.ARM64.Imported.InstructionObservation
  afterHash : List Observation
  suffixEvents : List Event

def Run (base delta : Address) (s : State) (log : Trace) : Prop :=
  ∃ a t out, Path base s log.prefixEvents a ∧ log.prefixEvents.length = 9 ∧
    Native.Entry (hashPC base) delta a ∧ Native.countAt a = count s ∧
    RunTo (hashPC base) delta a t log.beforeHash log.sha log.afterHash ∧
    Path base t log.suffixEvents out ∧ log.suffixEvents.length = 53 ∧
    out.status = .Running ∧ out.pc = reg s 30 ∧ out.sp = s.sp ∧
    (∀ r : Fin 11, reg out (BitVec.ofNat 5 (19+r.val)) = reg s (BitVec.ofNat 5 (19+r.val))) ∧
    Effect s.mem.read8 out.mem.read8 (tls s) (count s) ∧
    (∀ p, free s p → ¬region (tls s) 616 32 p → ¬region (tls s) 720 44 p →
      out.mem.cells p = s.mem.cells p)

def EqualAt (base delta : Address) : Prop :=
  ∀ s t, Entry base delta s → Entry base delta t → Public s t →
    ∃ log, Run base delta s log ∧ Run base delta t log

end Quic.MessageHash.ARM64
