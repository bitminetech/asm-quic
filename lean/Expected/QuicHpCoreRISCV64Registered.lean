import Expected.QuicHpCoreRegistered
import Expected.QuicHpCoreRISCV64Outcome

noncomputable section
namespace Quic.HpCore.RISCV64
open Quic.Baseline Quic.HpCore.Registered
open Quic.TlsHash.RISCV64

def registered : Model where
  profile := .linuxRV
  wrapper := fetchImage .linuxRV
  childAt := childPC
  depth := 1696
  budget := aesLimit + 53
  Guest := Invocation
  Trace := Trace
  entry base s := Entry s.mapping base s.machine s.rights ∧ Grants s.mapping base s.machine s.rights
  visible a b := a.mapping = b.mapping ∧ Public a.machine b.machine
  run base s := Run s.mapping base s.machine s.rights

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.HpCore.RISCV64
