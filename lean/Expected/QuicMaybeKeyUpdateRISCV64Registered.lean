import Expected.QuicKeyUpdateRISCV64Registered
import Expected.QuicMaybeKeyUpdateRegistered
import Expected.QuicMaybeKeyUpdateRISCV64Outcome

noncomputable section
namespace Quic.MaybeKeyUpdate.RISCV64
open Quic.Baseline Quic.MaybeKeyUpdate.Registered
open Quic.TlsHash.RISCV64

def registered : Model where
  profile := .linuxRV
  wrapper := fetchImage .linuxRV
  rotation := Quic.KeyUpdate.RISCV64.registered
  updateAt := updatePC
  timerAt := timerPC
  depth := 2096
  budget := 119 + 310 + 2 * 91280 + (59 + 3 * 91280) + (50 + 91280 + (59 + 3 * 91280))
  Guest := Invocation
  Trace := Trace
  entry base s := Entry s.mapping base s.machine s.rights ∧ Grants s.mapping base s.machine s.rights
  visible a b := a.mapping = b.mapping ∧ Public a.mapping a.machine b.machine
  run base s := Run s.mapping base s.machine s.rights

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.MaybeKeyUpdate.RISCV64
