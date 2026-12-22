import Expected.QuicFinishedMacRegistered
import Expected.QuicFinishedMacRISCV64Outcome

noncomputable section
namespace Quic.FinishedMac.RISCV64
open Quic.Baseline Quic.FinishedMac.Registered
open Quic.TlsHash.RISCV64

def registered : Model where
  profile := .linuxRV
  wrapper := fetchImage .linuxRV
  hashAt := hashPC
  expandAt := expandPC
  copyAt := copyPC
  hmacAt := hmacPC
  literalAt := fun b => b+14647
  keyOffset := 1656
  shaAt := shaPC
  depth := 1920
  budget n := 36 + 91280 + 2 + (32 + Native.budget n) + 11 + 37 + 9 + 21545 + 15
  Guest := Invocation
  count := fun s => count s.mapping s.machine
  Trace := Trace
  entry base s := Entry s.mapping base s.machine s.rights ∧ Grants s.mapping base s.machine s.rights
  visible a b := a.mapping = b.mapping ∧ Public a.mapping a.machine b.machine
  run base s := Run s.mapping base s.machine s.rights

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.FinishedMac.RISCV64
