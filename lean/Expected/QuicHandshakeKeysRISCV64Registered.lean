import Expected.QuicHandshakeKeysRegistered
import Expected.QuicHandshakeKeysRISCV64Outcome

noncomputable section
namespace Quic.HandshakeKeys.RISCV64
open Quic.Baseline Quic.HandshakeKeys.Registered
open Quic.TlsHash.RISCV64

def registered : Model where
  profile := .linuxRV
  wrapper := fetchImage .linuxRV
  saltAt := fun b => b+14240
  secretAt := secretPC
  installAt := installPC
  expandAt := expandPC
  extractAt := extractPC
  depth := 1856
  budget n := 64 + 2 * 22151 + 2 * (43 + (32 + Native.budget n) + 91280) + (48 + 2 * (59 + 3 * 91280)) + 91280
  Guest := Invocation
  count := fun s => count s.mapping s.machine
  Trace := Trace
  entry base s := Entry s.mapping base s.machine s.rights ∧ Grants s.mapping base s.machine s.rights
  visible a b := a.mapping = b.mapping ∧ Public a.mapping a.machine b.machine
  run base s := Run s.mapping base s.machine s.rights

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.HandshakeKeys.RISCV64
