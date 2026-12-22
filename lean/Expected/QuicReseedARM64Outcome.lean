import Expected.QuicReseedARM64Hash
namespace Quic.Reseed.ARM64
open Arm64 Quic.Baseline
open Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

set_option maxRecDepth 22000
set_option maxHeartbeats 1800000
variable {base delta a p : Address} {s t u : State}

structure Trace where
  saves : List Observation
  input : List Event
  sha : List Crypto.ARM64.Imported.InstructionObservation
  pop : List Event
  restores : List Observation

def Run (base delta : Address) (s : State) (log : Trace) :=
  ∃ a b c d out, ObservedReplay (wrapper base delta) s log.saves a ∧ log.saves.length = 7 ∧
    Path base delta a log.input b ∧ log.input.length = 18 ∧
    HashRun (shaPC base delta) b log.sha c ∧
    Path base delta c log.pop d ∧ log.pop.length = 1 ∧
    ObservedReplay (wrapper base delta) d log.restores out ∧ log.restores.length = 7 ∧
    out.pc = s.readReg64 .lr ∧ out.status = .Running ∧ out.sp = s.sp ∧
    (∀ i : Fin 11, out.readReg64 (.gpr (BitVec.ofNat 5 (19+i.val))) =
      s.readReg64 (.gpr (BitVec.ofNat 5 (19+i.val)))) ∧
    Updated s.mem.read8 out.mem.read8 (key s) (entropy s) ∧
    (∀ p, free s p → separate s p → out.mem.cells p = s.mem.cells p)

def EqualAt (base delta : Address) :=
  ∀ s t, Entry base delta s → Entry base delta t → Public s t →
    ∃ log, Run base delta s log ∧ Run base delta t log

end Quic.Reseed.ARM64
