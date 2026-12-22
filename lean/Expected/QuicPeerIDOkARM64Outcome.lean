import Expected.QuicPeerIDOkARM64Hash

namespace Quic.PeerIDOk.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

structure Log where
  start : List Event
  copy : List Quic.Copy.ARM64.Event
  afterCopy : List Event
  sha : List Crypto.ARM64.Imported.InstructionObservation
  compareArgs : List Event
  comparison : List Quic.BytesIs.ARM64.Event
  finish : List Event

def Returned (s out : State) :=
  out.pc = reg s 30 ∧ out.status = .Running ∧ out.sp = s.sp ∧
  (∀ i : Fin 11, reg out (BitVec.ofNat 5 (19+i.val)) = reg s (BitVec.ofNat 5 (19+i.val))) ∧
  reg out 0 = result s.mem.read8 (tls s) (size s) (extent s) ∧
  (∀ p, free s p → out.mem.cells p = s.mem.cells p)

def Run (base delta : Address) (s : State) (log : Log) :=
  ∃ a b c d f g out,
    Path base delta s log.start a ∧ log.start.length ≤ 32 ∧
    Quic.Copy.ARM64.Executes (copyPC base) log.copy a b ∧ log.copy.length ≤ 646 ∧
    Path base delta b log.afterCopy c ∧ log.afterCopy.length ≤ 9 ∧
    (if size s ≤ 42 then log.sha = [] ∧ d = c
     else HashRun (size s) (shaPC base delta) c log.sha d) ∧
    Path base delta d log.compareArgs f ∧ log.compareArgs.length ≤ 11 ∧
    Quic.BytesIs.ARM64.Invocation (comparePC base) (equalPC base) log.comparison f g ∧
    log.comparison.length ≤ 328 ∧
    Path base delta g log.finish out ∧ log.finish.length = 9 ∧ Returned s out

def EqualAt (base delta : Address) :=
  ∀ s t, Entry base delta s → Entry base delta t → Public s t →
    ∃ log, Run base delta s log ∧ Run base delta t log

end Quic.PeerIDOk.ARM64
