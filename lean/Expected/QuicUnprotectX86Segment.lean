import Expected.QuicUnprotectX86CopyEntry

namespace Quic.Unprotect.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)

structure SampleTrace where
  before : List Event
  nested : Option (List Quic.Copy.X86_64.Event)
  afterCopy : List Event

def SamplePath (base : Val) (s t : Cpu) (log : SampleTrace) :=
  ∃ a b, Path base s log.before a ∧ log.before.length ≤ 28 ∧
    (match log.nested with
      | none => a = b
      | some events => Quic.Copy.X86_64.Executes (copyPC base) events a b ∧ events.length = 20) ∧
    Path base b log.afterCopy t ∧ log.afterCopy.length ≤ 3

end Quic.Unprotect.X86_64
