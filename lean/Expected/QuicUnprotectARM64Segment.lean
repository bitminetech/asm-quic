import Expected.QuicUnprotectARM64CopyEntry

namespace Quic.Unprotect.ARM64
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)

structure SampleTrace where
  before : List Event
  nested : Option (List Quic.Copy.ARM64.Event)
  afterCopy : List Event

def SamplePath (os : OS) (base : Address) (s t : State) (log : SampleTrace) :=
  ∃ a b, Path (win os) base s log.before a ∧ log.before.length ≤ 26 ∧
    (match log.nested with
      | none => a = b
      | some events => Quic.Copy.ARM64.Executes (copyPC base) events a b ∧ events.length = 18) ∧
    Path (win os) base b log.afterCopy t ∧ log.afterCopy.length ≤ 3

end Quic.Unprotect.ARM64
