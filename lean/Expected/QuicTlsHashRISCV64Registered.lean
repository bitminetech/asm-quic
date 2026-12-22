import Expected.QuicTlsHashRegistered
import Expected.QuicTlsHashRISCV64Native

noncomputable section
namespace Quic.TlsHash.RISCV64
open Quic.Baseline Quic.TlsHash.Registered

structure Invocation where
  mapping : Placement
  machine : Crypto.RISCV64.SailPort.Machine
  rights : Native.Rights

def registered : Model where
  profile := .linuxRV
  wrapper := image .current
  sha := Crypto.RISCV64.image.toList
  destination := target .current
  depth := 592
  budget n := 32 + Native.budget n
  Guest := Invocation
  Trace := List Observation × List Crypto.RISCV64.Access × List Observation
  entry base s := Native.Entry s.mapping base s.machine s.rights
  visible a b := a.mapping = b.mapping ∧ PublicEquivalent a.machine b.machine ∧
    Native.countAt a.mapping a.machine = Native.countAt b.mapping b.machine
  count s := Native.countAt s.mapping s.machine
  run base s t := Native.Run s.mapping base s.machine t.1 t.2.1 t.2.2

def LinuxExpected : Prop := Equal (requirements (registered))

end Quic.TlsHash.RISCV64
