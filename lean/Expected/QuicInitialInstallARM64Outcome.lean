import Expected.QuicInitialInstallARM64Grants
import Expected.QuicInitialInstallARM64CopyEntry
namespace Quic.InitialInstall.ARM64
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HkdfExtract (atByte within)

open Quic.HeapFree.Registered (Event)

structure Trace where
  pre : List Event
  nested : Quic.InitialDerive.ARM64.Trace
  rx : List Event
  receive : List Quic.Copy.ARM64.Event
  tx : List Event
  transmit : List Quic.Copy.ARM64.Event
  tail : List Event

def Route (os : OS) (base : Address) (s out : State) (log : Trace) :=
  ∃ a b c d e f, Path (win os) base s log.pre a ∧ log.pre.length = 11 ∧
    (Quic.InitialDerive.ARM64.Entry os (childPC base) a ∧
     Quic.InitialDerive.ARM64.Grants os (childPC base) a) ∧
    Quic.InitialDerive.ARM64.RunTo os (childPC base) a b log.nested ∧
    Path (win os) base b log.rx c ∧ log.rx.length ≤ 16 ∧
    Quic.Copy.ARM64.Executes (copyPC base) log.receive c d ∧ log.receive.length ≤ 294 ∧
    Path (win os) base d log.tx e ∧ log.tx.length ≤ 15 ∧
    Quic.Copy.ARM64.Executes (copyPC base) log.transmit e f ∧ log.transmit.length ≤ 294 ∧
    Path (win os) base f log.tail out ∧ log.tail.length = 13

def Run (os : OS) (base : Address) (s : State) (trace : Trace) :=
  ∃ out, Route os base s out trace ∧
    out.status = .Running ∧ out.pc = reg s 30 ∧ out.sp = s.sp ∧
    (∀ i : Fin 11, reg out (BitVec.ofNat 5 (19+i.val)) = reg s (BitVec.ofNat 5 (19+i.val))) ∧
    Post (bottom s) 2112 (pointers base s) (count s) s.mem.read8 out.mem.read8

def EqualAt (os : OS) (base : Address) : Prop :=
  ∀ s t, Entry os base s ∧ Grants os base s ∧ CopyCode base s →
    Entry os base t ∧ Grants os base t ∧ CopyCode base t → Public s t →
    ∃ trace, Run os base s trace ∧ Run os base t trace

end Quic.InitialInstall.ARM64
