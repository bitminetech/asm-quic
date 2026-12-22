import Expected.QuicRandomRegistered
import Expected.QuicRandomRISCV64Outcome
import Expected.QuicTlsHashRISCV64Registered

noncomputable section
namespace Quic.Random.RISCV64
open Quic.Baseline Quic.Random.Registered
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)

def registered : Model where
  profile := .linuxRV
  wrapper := fetchImage .linuxRV
  sha := (Quic.TlsHash.RISCV64.registered).sha
  copy := Quic.Copy.RISCV64.imageBytes.map UInt8.ofBitVec
  copyAt := (fun b => offset b copyOff)
  destination := shaPC
  depth := 704
  overhead := 32
  perBlock := 22 + 260 + Native.budget 40
  Guest := Invocation
  Trace := List Event × List Round × List Event
  entry base s := Entry s.mapping base s.machine s.rights
  visible a b := a.mapping = b.mapping ∧ Public a.machine b.machine
  run base s t := Run s.mapping base s.machine t.1 t.2.1 t.2.2

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.Random.RISCV64
