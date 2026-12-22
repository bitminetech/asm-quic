import Expected.QuicSendVNRegistered
import Expected.QuicSendVNRISCV64Log
import Expected.QuicTlsHashRISCV64Registered

noncomputable section
namespace Quic.SendVN.RISCV64
open Quic.Baseline Quic.SendVN.Registered
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)

def registered : Model where
  profile := .linuxRV
  wrapper := fetchImage .linuxRV
  sha := (Quic.TlsHash.RISCV64.registered).sha
  copy := Quic.Copy.RISCV64.imageBytes.map UInt8.ofBitVec
  copyAt := (fun b => offset b copyOff)
  destination := shaPC
  depth := 864
  randomAt := randomPC
  actionAt := actionPC
  actionCode := Quic.Action.RISCV64.image
  hashSteps := Native.budget
  Guest := Invocation
  Trace := List Event × List Quic.Action.Registered.InstructionEvent × ResultLog
  entry base s := Entry s.mapping base s.machine s.rights
  visible a b := a.mapping = b.mapping ∧ Public a.mapping a.machine b.machine
  run base s t := Run s.mapping base s.machine t.1 t.2.1 t.2.2

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.SendVN.RISCV64
