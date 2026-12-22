import Expected.QuicPeerIDOkRegistered
import Expected.QuicPeerIDOkRISCV64Outcome
import Expected.QuicTlsHashRISCV64Registered

noncomputable section
namespace Quic.PeerIDOk.RISCV64
open Quic.Baseline Quic.PeerIDOk.Registered
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)

def registered : Model where
  profile := .linuxRV
  wrapper := fetchImage .linuxRV
  sha := (Quic.TlsHash.RISCV64.registered).sha
  copy := Quic.Copy.RISCV64.imageBytes.map UInt8.ofBitVec
  copyAt := (fun b => offset b copyOff)
  destination := shaPC
  depth := 848
  compareAt := (fun b => offset b compareOff)
  equalAt := (fun b => offset b equalOff)
  hashSteps := Native.budget
  Guest := Invocation
  Trace := List Event × List Crypto.RISCV64.Access × List Event
  entry base s := Entry s.mapping base s.machine s.rights
  visible a b := a.mapping = b.mapping ∧ Public a.mapping a.machine b.machine
  run base s t := Run s.mapping base s.machine t.1 t.2.1 t.2.2

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.PeerIDOk.RISCV64
