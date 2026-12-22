import Expected.QuicFinishedMacARM64Supply

namespace Quic.FinishedMac.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Crypto.ARM64.Imported (InstructionObservation)

def Exit (base : Address) (s t : State) : Prop :=
  t.sp = s.sp ∧ t.pc = reg s 30 ∧ t.status = .Running ∧ reg t 0 = 0 ∧
  (∀ r : Fin 11, reg t (BitVec.ofNat 5 (19+r.val)) = reg s (BitVec.ofNat 5 (19+r.val))) ∧
  Post (bottom s) 1792 (pointers base s) (count s) s.mem.read8 t.mem.read8

structure Trace where
  initial : List Event
  expand : Quic.ExpandLabel.ARM64.Trace
  setup : List Event
  beforeHash : List Observation
  sha : List InstructionObservation
  afterHash : List Observation
  transfer : List Event
  copy : List Quic.Copy.ARM64.Event
  prepare : List Event
  hmac : List InstructionObservation
  final : List Event

def Run (os : OS) (base delta : Address) (s : State) (log : Trace) : Prop :=
  ∃ a b c d f g h i out,
    Path (win os) base s log.initial a ∧ log.initial.length = 35 ∧
    Quic.ExpandLabel.ARM64.Entry os (expandPC base) a ∧
    Quic.ExpandLabel.ARM64.RunTo os (expandPC base) a b log.expand ∧
    Path (win os) base b log.setup c ∧ log.setup.length = 2 ∧
    Native.Entry (hashPC base) delta c ∧ Native.countAt c = count s ∧
    Quic.MessageHash.ARM64.RunTo (hashPC base) delta c d log.beforeHash log.sha log.afterHash ∧
    Path (win os) base d log.transfer f ∧ log.transfer.length = 11 ∧
    Quic.Copy.ARM64.Executes (copyPC base) log.copy f g ∧ log.copy.length = 30 ∧
    Path (win os) base g log.prepare h ∧ log.prepare.length = 9 ∧
    Quic.HkdfExtract.ARM64.Run (hmacPC (win os) base) h log.hmac i ∧ log.hmac.length ≤ 21741 ∧
    Path (win os) base i log.final out ∧ log.final.length = 8 ∧ Exit base s out

def EqualAt (os : OS) (base delta : Address) : Prop :=
  ∀ s t, Entry os base s ∧ Supply os base delta s → Entry os base t ∧ Supply os base delta t →
    Public s t → ∃ log, Run os base delta s log ∧ Run os base delta t log

end Quic.FinishedMac.ARM64
