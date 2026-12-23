import Expected.QuicUnprotectRegistered
import Expected.QuicUnprotectRISCV64Outcome

noncomputable section
namespace Quic.Unprotect.RISCV64
open Quic.Baseline Quic.Unprotect.Registered
open Quic.TlsHash.RISCV64

def registered : Model where
  profile := .linuxRV
  wrapper := fetchImage .linuxRV
  childAt := childPC
  copyAt := copyPC
  maskAt := maskPC
  depth := 1824
  budget := 4000500
  Guest := Invocation
  Trace := Trace
  entry base s := Allowed s.mapping base s.machine s.rights
  visible a b := a.mapping = b.mapping ∧ Public a.machine b.machine
  run base s log := Run s.mapping base s.machine s.rights log ∧ steps log ≤ 4000500

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.Unprotect.RISCV64
