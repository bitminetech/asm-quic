import Expected.QuicPut24Contract
import Requirements.QuicCCAcked

namespace Quic.CCAckedRFC.Registered

open Quic.Put24.Contract Quic.CCAcked

structure Site where
  distance : Nat
  call : List UInt8
  continuation : List UInt8

def linkedEntry : Profile → Word
  | .linuxX86 => 0x240f90
  | .windowsX86 => 0x14001c9d0
  | .macosX86 => 0x1000126e0
  | .linuxArm => 0x2514a0
  | .windowsArm => 0x14001b170
  | .macosArm => 0x100012280
  | .linuxRV => 0x55db0

def incoming : Profile → Site
  | .linuxX86 => ⟨814, [0xe8, 0x29, 0x03, 0x00, 0x00], [0xe9, 0xe7, 0xfe, 0xff, 0xff]⟩
  | .windowsX86 => ⟨814, [0xe8, 0x29, 0x03, 0x00, 0x00], [0xe9, 0xe7, 0xfe, 0xff, 0xff]⟩
  | .macosX86 => ⟨814, [0xe8, 0x29, 0x03, 0x00, 0x00], [0xe9, 0xe7, 0xfe, 0xff, 0xff]⟩
  | .linuxArm => ⟨732, [0xb7, 0x00, 0x00, 0x94], [0xc8, 0xff, 0xff, 0x17]⟩
  | .windowsArm => ⟨732, [0xb7, 0x00, 0x00, 0x94], [0xc8, 0xff, 0xff, 0x17]⟩
  | .macosArm => ⟨732, [0xb7, 0x00, 0x00, 0x94], [0xc8, 0xff, 0xff, 0x17]⟩
  | .linuxRV => ⟨640, [0xef, 0x00, 0x00, 0x28], [0x81, 0xb7]⟩

def terminalPadding : List UInt8 := []

def returnPC {profile : Profile} (load : Load profile) : Word :=
  relativeAddress load.actualCall profile.callLength

def LinkedCall (profile : Profile) (load : Load profile) (byte : Word → BitVec 8)
    (cc : Word) : Prop :=
  let site := incoming profile
  let text := site.call ++ site.continuation
  load.linkedEntry = linkedEntry profile ∧
  load.linkedCall = linkedEntry profile - BitVec.ofNat 64 site.distance ∧
  load.displacement = BitVec.ofNat 64 site.distance ∧
  (Quic.Baseline.Region.mk load.actualCall text.length).Valid ∧
  Apart cc stateSize load.actualCall text.length ∧
  ∀ i (hi : i < text.length), byte (relativeAddress load.actualCall i) = text[i].toBitVec

/-- Fixed public machine history, a constant retire charge and an event
cost depending only on the architectural observation. -/
def duration (retireCost : Nat) (eventCost : TraceEvent → Nat) (trace : List TraceEvent) : Nat :=
  trace.length * retireCost + (trace.map eventCost).sum

end Quic.CCAckedRFC.Registered
