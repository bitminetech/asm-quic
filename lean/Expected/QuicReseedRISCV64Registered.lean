import Expected.QuicReseedRegistered
import Expected.QuicReseedRISCV64Outcome
import Expected.QuicTlsHashRISCV64Registered

noncomputable section
namespace Quic.Reseed.RISCV64
open Quic.Baseline Quic.Reseed.Registered
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)

def registered : Model where
  profile := .linuxRV
  wrapper := rvImage
  sha := (Quic.TlsHash.RISCV64.registered).sha
  destination := shaPC
  depth := 688
  budget := 54 + Native.budget 64
  Guest := Invocation
  Trace := List Event × List Crypto.RISCV64.Access × List Event
  entry base s := Entry s.mapping base s.machine s.rights
  visible a b := a.mapping = b.mapping ∧ Public a.machine b.machine
  run base s t := Run s.mapping base s.machine t.1 t.2.1 t.2.2

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.Reseed.RISCV64
