import Expected.QuicExpandLabelRegistered
import Expected.QuicExpandLabelRISCV64Outcome
import Models.AsmCrypto.HKDFSHA256Image

noncomputable section
namespace Quic.ExpandLabel.RISCV64
open Quic.Baseline Quic.ExpandLabel.Registered
open Quic.TlsHash.RISCV64

def registered : Model where
  profile := .linuxRV
  wrapper := fetchImage .linuxRV
  copyAt := fun b => offset b copyOff
  hmacAt := hmacPC
  expandAt := fun b => hmacPC b + BitVec.ofInt 64 Crypto.HKDFSHA256.RISCV64.expand.offset
  shaAt := fun b => hmacPC b + BitVec.ofInt 64 Crypto.HMACSHA256.RISCV64.sha256Offset
  depth := 1520
  Guest := Invocation
  Trace := Trace
  entry base s := Entry s.mapping base s.machine s.rights
  visible a b := a.mapping = b.mapping ∧ Public a.mapping a.machine b.machine
  run base s := Executes s.mapping base s.machine s.rights

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.ExpandLabel.RISCV64
