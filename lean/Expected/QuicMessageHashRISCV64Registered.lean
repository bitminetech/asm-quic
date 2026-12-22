import Expected.QuicMessageHashRegistered
import Expected.QuicMessageHashRISCV64Outcome

noncomputable section
namespace Quic.MessageHash.RISCV64
open Quic.Baseline Quic.MessageHash.Registered
open Quic.TlsHash.RISCV64

def registered : Model where
  child := Quic.TlsHash.RISCV64.registered
  destination := hashPC
  depth := 720
  budget n := 277 + (32 + Native.budget n)
  Guest := Invocation
  Trace := Trace
  entry base s := Entry s.mapping base s.machine s.rights
  visible a b := a.mapping = b.mapping ∧ Public a.mapping a.machine b.machine
  count s := count s.mapping s.machine
  run base s := Run s.mapping base s.machine s.rights

def LinuxExpected : Prop := Equal (requirements registered)

end Quic.MessageHash.RISCV64
