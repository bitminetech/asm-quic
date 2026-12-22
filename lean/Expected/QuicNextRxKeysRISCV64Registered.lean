import Expected.QuicNextRxKeysRegistered
import Expected.QuicNextRxKeysRISCV64Outcome

noncomputable section
namespace Quic.NextRxKeys.RISCV64
open Quic.Baseline Quic.NextRxKeys.Registered
open Quic.TlsHash.RISCV64

def registered : Model where
  profile := .linuxRV
  wrapper := fetchImage .linuxRV
  poolAt := fun b => childPC b+4150
  deriveAt := childPC
  updateAt := fun b => b+13983
  expandAt := expandPC
  depth := 1824
  budget := 50 + 91280 + (59 + 3 * 91280)
  Guest := Invocation
  Trace := Trace
  entry base s := Entry s.mapping base s.machine s.rights ∧ Grants s.mapping base s.machine s.rights
  visible a b := a.mapping = b.mapping ∧ Public a.mapping a.machine b.machine
  run base s := Run s.mapping base s.machine s.rights

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.NextRxKeys.RISCV64
