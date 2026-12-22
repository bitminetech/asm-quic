import Expected.QuicDeriveKeysRegistered
import Expected.QuicDeriveKeysRISCV64Outcome

noncomputable section
namespace Quic.DeriveKeys.RISCV64
open Quic.Baseline Quic.DeriveKeys.Registered
open Quic.TlsHash.RISCV64

def registered : Model where
  profile := .linuxRV
  wrapper := fetchImage .linuxRV
  poolAt := fun b => b+4150
  expandAt := expandPC
  depth := 1632
  budget := 59 + 3 * 91280
  Guest := Invocation
  Trace := Trace
  entry base s := Entry s.mapping base s.machine s.rights ∧ Grants s.mapping base s.machine s.rights
  visible a b := a.mapping = b.mapping ∧ Public a.machine b.machine
  run base s := Run s.mapping base s.machine s.rights

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.DeriveKeys.RISCV64
