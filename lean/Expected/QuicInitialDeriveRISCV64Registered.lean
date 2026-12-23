import Expected.QuicInitialDeriveRegistered
import Expected.QuicInitialDeriveRISCV64Outcome

noncomputable section
namespace Quic.InitialDerive.RISCV64
open Quic.Baseline Quic.InitialDerive.Registered
open Quic.TlsHash.RISCV64

def registered : Model where
  profile := .linuxRV
  wrapper := fetchImage .linuxRV
  copyAt := copyPC
  extractAt := fun base => hmacPC base + 304
  expandAt := expandPC
  deriveAt := derivePC
  poolAt base := base+3872
  depth := 2048
  budget _ := 386 + 22000 + 2 * (9 + 91280 + 3 + (59 + 3 * 91280)) + 15
  Guest := Invocation
  count := fun s => count s.mapping s.machine
  Trace := Trace
  entry base s := Entry s.mapping base s.machine s.rights ∧ Grants s.mapping base s.machine s.rights
  visible a b := a.mapping = b.mapping ∧ Public a.mapping a.machine b.machine
  run base s := Run s.mapping base s.machine s.rights

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.InitialDerive.RISCV64
