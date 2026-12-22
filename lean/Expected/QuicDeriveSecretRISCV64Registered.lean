import Expected.QuicDeriveSecretRegistered
import Expected.QuicDeriveSecretRISCV64Outcome

noncomputable section
namespace Quic.DeriveSecret.RISCV64
open Quic.Baseline Quic.DeriveSecret.Registered
open Quic.TlsHash.RISCV64

def registered : Model where
  profile := .linuxRV
  wrapper := fetchImage .linuxRV
  hashAt := hashPC
  expandAt := expandPC
  shaAt := shaPC
  depth := 1632
  budget n := 43 + (32 + Native.budget n) + 91280
  Guest := Invocation
  count := fun s => count s.mapping s.machine
  Trace := Trace
  entry base s := Entry s.mapping base s.machine s.rights ∧ Grants s.mapping base s.machine s.rights
  visible a b := a.mapping = b.mapping ∧ Public a.mapping a.machine b.machine
  run base s := Run s.mapping base s.machine s.rights

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.DeriveSecret.RISCV64
