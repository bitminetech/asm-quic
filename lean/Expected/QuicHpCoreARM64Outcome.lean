import Expected.QuicHpCoreARM64Grants
import Expected.QuicHpCoreOutcome

namespace Quic.HpCore.ARM64
open Arm64 Quic.Baseline
open Crypto.Baseline (BorrowScope)
open Crypto.AES128CTR.ARM64 (CtrNativeRun)
open Quic.HeapFree.Registered (Event)

structure Trace where
  pre : List Event
  aes : List Crypto.ARM64.Imported.InstructionObservation
  tail : List Event

def RunTo (os : OS) (base : Address) (s out : State) (log : Trace) :=
  (∃ t u, Path (win os) base s log.pre t ∧ log.pre.length = 28 ∧
    CtrNativeRun (childPC os base) t log.aes u ∧ log.aes.length ≤ aesLimit ∧
    Path (win os) base u log.tail out ∧ log.tail.length = 11) ∧
  out.status = .Running ∧ out.pc = reg s 30 ∧ out.sp = s.sp ∧
  (∀ i : Fin 11, reg out (BitVec.ofNat 5 (19+i.val)) = reg s (BitVec.ofNat 5 (19+i.val))) ∧
  reg out 0 = 0 ∧ Post (bottom s) 1616 (pointers s) s.mem.read8 out.mem.read8

def Run (os : OS) (base : Address) (s : State) (log : Trace) :=
  ∃ out, RunTo os base s out log

def EqualAt (os : OS) (base : Address) :=
  ∀ (s t : State) (l r : BorrowScope), Entry os base s ∧ Grants os base s l →
    Entry os base t ∧ Grants os base t r → Public s t →
    ∃ trace, Run os base s trace ∧ Run os base t trace

end Quic.HpCore.ARM64
