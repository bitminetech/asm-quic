import Expected.QuicAppFramesGateCall
import Expected.QuicAppFramesRISCV64Platform
import Expected.QuicMayElicitRVBaseline

noncomputable section
namespace Quic.AppFrames.RISCV64

open Quic.RISCV64.LinuxRAM
open Quic.AppFrames.Registered
open Quic.Put24.Contract (Load)
open MayElicit.Contract

def gateArgs (a : Invocation) (s : RAMMachine) : MayElicit.RVImage.Args :=
  ⟨s,childSP .linuxRV a.b,(s.regs.get? .x1).getD 0,a.b.connection,a.b.packet+40,gateSpace .linuxRV a.b,
    localPtr .linuxRV a.b 48,localPtr .linuxRV a.b 56,a.physical,mapping a s⟩

def gateInvocation (a : Invocation) (ring : Load .linuxRV) (s : RAMMachine) : MayElicit.RVImage.Invocation :=
  ⟨ring,gateArgs a s,fun v => (a.b.scratch .linuxRV).Contains v⟩

def gateRun (a : Invocation) (ring : Load .linuxRV) (s : RAMMachine) :=
  MayElicit.RVImage.executed (gateInvocation a ring s).args

def gateGranted (a : Invocation) (ring : Load .linuxRV) (s : RAMMachine) :=
  MayElicit.RVImage.machine.Admitted (gateInvocation a ring s)

def gateChildren (a : Invocation) (ring : Load .linuxRV) (rest : Children RAMMachine) :=
  withGate rest (gateRun a ring) (gateGranted a ring)

end Quic.AppFrames.RISCV64
