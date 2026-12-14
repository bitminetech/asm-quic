import Expected.QuicPut24Contract
import Requirements.QuicCCAcked

namespace Quic.CCAckedRFC.Registered

open Quic.Put24.Contract Quic.CCAcked

structure Site where
  distance : Nat
  call : List UInt8
  continuation : List UInt8

def incoming : Profile → Site
  | .linuxX86 | .windowsX86 | .macosX86 =>
    ⟨0x442, [0xe8, 0x3d, 0x04, 0x00, 0x00], [0xeb, 0x8b]⟩
  | .linuxArm | .windowsArm | .macosArm =>
    ⟨0x3bc, [0xef, 0x00, 0x00, 0x94], [0xe7, 0xff, 0xff, 0x17]⟩
  | .linuxRV =>
    ⟨0x348, [0xef, 0x00, 0x80, 0x34], [0x55, 0xb7]⟩

def terminalPadding : List UInt8 := []

def returnPC {profile : Profile} (load : Load profile) : Word :=
  relativeAddress load.actualCall profile.callLength

def LinkedCall (profile : Profile) (load : Load profile) (byte : Word → BitVec 8)
    (cc : Word) : Prop :=
  let site := incoming profile
  let text := site.call ++ site.continuation
  load.linkedCall = load.linkedEntry - BitVec.ofNat 64 site.distance ∧
  load.displacement = BitVec.ofNat 64 site.distance ∧
  (Quic.Baseline.Region.mk load.actualCall text.length).Valid ∧
  Apart cc stateSize load.actualCall text.length ∧
  ∀ i (hi : i < text.length), byte (relativeAddress load.actualCall i) = text[i].toBitVec

/-- Fixed public machine history, a constant retire charge and an event
cost depending only on the architectural observation. -/
def duration (retireCost : Nat) (eventCost : TraceEvent → Nat) (trace : List TraceEvent) : Nat :=
  trace.length * retireCost + (trace.map eventCost).sum

end Quic.CCAckedRFC.Registered
