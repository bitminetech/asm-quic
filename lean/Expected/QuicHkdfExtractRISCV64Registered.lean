import Expected.QuicHkdfExtractRegistered
import Expected.QuicHkdfExtractRISCV64Outcome
import Models.AsmCrypto.HKDFSHA256Image

noncomputable section
namespace Quic.HkdfExtract.RISCV64
open Quic.Baseline Quic.HkdfExtract.Registered
open Quic.TlsHash.RISCV64

def registered : Model where
  profile := .linuxRV
  wrapper := fetchImage .linuxRV
  copyAt := fun b => offset b copyOff
  zeroAt := fun b => offset b zeroOff
  hmacAt := hmacPC
  extractAt := fun b => hmacPC b + BitVec.ofInt 64 Crypto.HKDFSHA256.RISCV64.extract.offset
  shaAt := fun b => hmacPC b + BitVec.ofInt 64 Crypto.HMACSHA256.RISCV64.sha256Offset
  depth := 1312
  Guest := Invocation
  Trace := Trace
  entry base s := Entry s.mapping base s.machine s.rights
  visible a b := a.mapping = b.mapping ∧ Public a.mapping a.machine b.machine
  run base s := Executes s.mapping base s.machine s.rights

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.HkdfExtract.RISCV64
