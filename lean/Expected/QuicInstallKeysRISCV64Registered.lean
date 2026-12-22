import Expected.QuicInstallKeysRegistered
import Expected.QuicInstallKeysRISCV64Outcome

noncomputable section
namespace Quic.InstallKeys.RISCV64
open Quic.Baseline Quic.InstallKeys.Registered
open Quic.TlsHash.RISCV64

def registered : Model where
  profile := .linuxRV
  wrapper := fetchImage .linuxRV
  poolAt := fun b => childPC b+4150
  deriveAt := childPC
  depth := 1744
  budget := 48 + 2 * (59 + 3 * 91280)
  Guest := Invocation
  Trace := Trace
  entry base s := Entry s.mapping base s.machine s.rights ∧ Grants s.mapping base s.machine s.rights
  visible a b := a.mapping = b.mapping ∧ Public a.mapping a.machine b.machine
  run base s := Run s.mapping base s.machine s.rights

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.InstallKeys.RISCV64
