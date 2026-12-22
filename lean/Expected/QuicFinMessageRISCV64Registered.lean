import Expected.QuicFinMessageRegistered
import Expected.QuicFinMessageRISCV64Outcome

noncomputable section
namespace Quic.FinMessage.RISCV64
open Quic.Baseline Quic.FinMessage.Registered
open Quic.TlsHash.RISCV64

def registered : Model where
  profile := .linuxRV
  wrapper := fetchImage .linuxRV
  macAt := macPC
  depth := 2032
  budget n := 40 + 36 + 91280 + 2 + (32 + Native.budget n) + 11 + 37 + 9 + 21545 + 15
  Guest := Invocation
  count := fun s => count s.mapping s.machine
  Trace := Trace
  entry base s := Entry s.mapping base s.machine s.rights ∧ Grants s.mapping base s.machine s.rights
  visible a b := a.mapping = b.mapping ∧ Public a.mapping a.machine b.machine
  run base s := Run s.mapping base s.machine s.rights

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.FinMessage.RISCV64
