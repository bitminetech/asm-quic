import Expected.QuicUnprotectRISCV64CopyEntry
noncomputable section
namespace Quic.Unprotect.RISCV64
open Quic.RISCV64.LinuxRAM Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)

structure SampleTrace where
  before : List Event
  nested : Option (List Quic.Copy.RISCV64.Event)
  afterCopy : List Event

def SamplePath (base : Address) (s t : RAMMachine) (log : SampleTrace) :=
  ∃ a b, Path base s log.before a ∧ log.before.length ≤ 129 ∧
    (match log.nested with
      | none => a = b
      | some events => Quic.Copy.RISCV64.ObservedReplay a events b ∧ events.length ≤ 7*16+9) ∧
    Path base b log.afterCopy t ∧ log.afterCopy.length ≤ 2

end Quic.Unprotect.RISCV64
