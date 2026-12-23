import Expected.QuicInitialInstallRegistered
import Expected.QuicInitialInstallRISCV64Outcome

noncomputable section
namespace Quic.InitialInstall.RISCV64
open Quic.Baseline Quic.InitialInstall.Registered
open Quic.TlsHash.RISCV64

def registered : Model where
  profile := .linuxRV
  wrapper := fetchImage .linuxRV
  childAt := childPC
  copyAt := copyPC
  depth := 2272
  budget _ := 17 + 752783 + 17 + 345 + 16 + 345 + 20
  Guest := Invocation
  count := fun s => count s.mapping s.machine
  Trace := Trace
  entry base s := Entry s.mapping base s.machine s.rights ∧ Grants s.mapping base s.machine s.rights ∧ CopyResources s.mapping base s.machine
  visible a b := a.mapping = b.mapping ∧ Public a.mapping a.machine b.machine
  run base s := Run s.mapping base s.machine s.rights

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.InitialInstall.RISCV64
