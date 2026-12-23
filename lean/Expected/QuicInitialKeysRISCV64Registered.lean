import Expected.QuicInitialKeysRegistered
import Expected.QuicInitialKeysRISCV64Outcome

noncomputable section
namespace Quic.InitialKeys.RISCV64
open Quic.Baseline Quic.InitialKeys.Registered
open Quic.TlsHash.RISCV64

def registered : Model where
  profile := .linuxRV
  wrapper := fetchImage .linuxRV
  childAt := childPC
  depth := 2160
  budget n := if n ≤ 20 then 39 + 752783 else 35
  Guest := Invocation
  count := fun s => count s.mapping s.machine
  Trace := Trace
  entry base s := Entry s.mapping base s.machine s.rights ∧ Grants s.mapping base s.machine s.rights
  visible a b := a.mapping = b.mapping ∧ Public a.mapping a.machine b.machine
  run base s := Run s.mapping base s.machine s.rights

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.InitialKeys.RISCV64
