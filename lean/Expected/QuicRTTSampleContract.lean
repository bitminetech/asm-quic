import Expected.QuicPut24Contract
import Requirements.QuicRTTSample

namespace Quic.RTTSample.Registered

open Quic.Put24.Contract (Load Profile)

structure Site where
  distance : Nat
  call : List UInt8
  continuation : List UInt8

def incoming : Profile → Site
  | .linuxX86 | .windowsX86 | .macosX86 =>
    ⟨0x12a, [0xe8, 0x25, 0x01, 0x00, 0x00], [0x48, 0xf7, 0x44, 0x24, 0x10, 0x01, 0x00, 0x00, 0x00]⟩
  | .linuxArm | .windowsArm | .macosArm =>
    ⟨0x10c, [0x43, 0x00, 0x00, 0x94], [0x99, 0x06, 0x00, 0x36]⟩
  | .linuxRV =>
    ⟨0xee, [0xef, 0x00, 0xe0, 0x0e], [0x93, 0xf2, 0x1b, 0x00]⟩

/-- The high half of the last aligned Sail fetch granule on Linux RV64GC. -/
def terminalPadding : List UInt8 := [0x13, 0x00]

def returnPC {profile : Profile} (load : Load profile) : Word :=
  relativeAddress load.actualCall profile.callLength

def LinkedCall (profile : Profile) (load : Load profile) (byte : Word → BitVec 8)
    (conn : Word) : Prop :=
  let site := incoming profile
  let text := site.call ++ site.continuation
  load.linkedCall = load.linkedEntry - BitVec.ofNat 64 site.distance ∧
  load.displacement = BitVec.ofNat 64 site.distance ∧
  (Quic.Baseline.Region.mk load.actualCall text.length).Valid ∧
  Apart conn connectionSize load.actualCall text.length ∧
  ∀ i (hi : i < text.length), byte (relativeAddress load.actualCall i) = text[i].toBitVec

/-- Fixed public machine history, a constant retire charge and an event
cost depending only on the architectural observation. -/
def duration (retireCost : Nat) (eventCost : TraceEvent → Nat) (trace : List TraceEvent) : Nat :=
  trace.length * retireCost + (trace.map eventCost).sum

end Quic.RTTSample.Registered
