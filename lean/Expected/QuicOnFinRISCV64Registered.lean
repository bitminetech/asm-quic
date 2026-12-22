import Expected.QuicOnFinRegistered
import Expected.QuicOnFinRISCV64Outcome

noncomputable section
namespace Quic.OnFin.RISCV64
open Quic.Baseline Quic.OnFin.Registered
open Quic.TlsHash.RISCV64

def registered : Model where
  profile := .linuxRV
  wrapper := fetchImage .linuxRV
  macAt := macPC
  equalAt := equalPC
  depth := 2112
  budget n := 557 + 36 + 91280 + 2 + (32 + Native.budget n) + 11 + 37 + 9 + 21545 + 15
  Guest := Invocation
  count := fun s => count s.mapping s.machine
  Trace := Trace
  entry base s := Entry s.mapping base s.machine s.rights ∧ Grants s.mapping base s.machine s.rights
  visible a b := a.mapping = b.mapping ∧ Public a.mapping a.machine b.machine
  run base s := Run s.mapping base s.machine s.rights

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.OnFin.RISCV64
