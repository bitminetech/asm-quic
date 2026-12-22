import Expected.QuicAppKeysRegistered
import Expected.QuicAppKeysRISCV64Outcome

noncomputable section
namespace Quic.AppKeys.RISCV64
open Quic.Baseline Quic.AppKeys.Registered
open Quic.TlsHash.RISCV64

def registered : Model where
  profile := .linuxRV
  wrapper := fetchImage .linuxRV
  trafficAt := fun b => b+14200
  secretAt := secretPC
  installAt := installPC
  nextAt := nextPC
  depth := 1936
  budget n := 46 + 2 * (43 + (32 + Native.budget n) + 91280) + (48 + 2 * (59 + 3 * 91280)) + (50 + 91280 + (59 + 3 * 91280))
  Guest := Invocation
  count := fun s => count s.mapping s.machine
  Trace := Trace
  entry base s := Entry s.mapping base s.machine s.rights ∧ Grants s.mapping base s.machine s.rights
  visible a b := a.mapping = b.mapping ∧ Public a.mapping a.machine b.machine
  run base s := Run s.mapping base s.machine s.rights

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.AppKeys.RISCV64
