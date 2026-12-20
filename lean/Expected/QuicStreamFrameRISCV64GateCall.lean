import Expected.QuicStreamFrameGateCall
import Expected.QuicStreamFrameRISCV64Platform
import Expected.QuicMayElicitRVBaseline

noncomputable section
namespace Quic.StreamFrame.RISCV64

open Quic.RISCV64.LinuxRAM
open Quic.StreamFrame.Registered
open Quic.Put24.Contract (Load)
open MayElicit.Contract

def gateArgs (a : Invocation) (s : RAMMachine) : MayElicit.RVImage.Args :=
  ⟨s,childSP .linuxRV a.b,a.b.entry+70,a.b.connection,a.b.packet+40,a.b.request+40,
    localPtr .linuxRV a.b 112,localPtr .linuxRV a.b 120,a.physical,mapping a s⟩

def gateCall (a : Invocation) (ring : Load .linuxRV) (s : RAMMachine) : MayElicit.RVImage.Invocation :=
  ⟨ring,gateArgs a s,fun v => (a.b.scratch .linuxRV).Contains v⟩

def gateRun (a : Invocation) (ring : Load .linuxRV) (s : RAMMachine) :=
  MayElicit.RVImage.executed (gateCall a ring s).args

def gateGranted (a : Invocation) (ring : Load .linuxRV) (s : RAMMachine) :=
  MayElicit.RVImage.machine.Admitted (gateCall a ring s)

def gateChildren (a : Invocation) (ring : Load .linuxRV) (rest : Children RAMMachine) :=
  withGate rest (gateRun a ring) (gateGranted a ring)

end Quic.StreamFrame.RISCV64
