import Expected.QuicPut24Contract
import Requirements.QuicRTTSample

namespace Quic.RTTSample.Registered

open Quic.Put24.Contract (Load Profile)

structure Site where
  distance : Nat
  call : List UInt8
  continuation : List UInt8

def linkedEntry : Profile → Word
  | .linuxX86 => 0x23f8a0
  | .windowsX86 => 0x14001b260
  | .macosX86 => 0x100010f70
  | .linuxArm => 0x24f5f0
  | .windowsArm => 0x140019200
  | .macosArm => 0x100010310
  | .linuxRV => 0x543e0

def incoming : Profile → Site
  | .linuxX86 | .windowsX86 | .macosX86 =>
    ⟨71, [0xe8, 0x42, 0x00, 0x00, 0x00], [0x48, 0x83, 0x7b, 0x10, 0x00]⟩
  | .linuxArm | .windowsArm | .macosArm =>
    ⟨76, [0x13, 0x00, 0x00, 0x94], [0x69, 0x0a, 0x40, 0xf9]⟩
  | .linuxRV => ⟨78, [0xef, 0x00, 0xe0, 0x04], [0x83, 0xb2, 0x04, 0x01]⟩

/-- The high half of the last aligned Sail fetch granule on Linux RV64GC. -/
def terminalPadding : List UInt8 := [0x13, 0x00]

def returnPC {profile : Profile} (load : Load profile) : Word :=
  relativeAddress load.actualCall profile.callLength

def LinkedCall (profile : Profile) (load : Load profile) (byte : Word → BitVec 8)
    (conn : Word) : Prop :=
  let site := incoming profile
  let text := site.call ++ site.continuation
  load.linkedEntry = linkedEntry profile ∧
  load.linkedCall = linkedEntry profile - BitVec.ofNat 64 site.distance ∧
  load.displacement = BitVec.ofNat 64 site.distance ∧
  (Quic.Baseline.Region.mk load.actualCall text.length).Valid ∧
  Apart conn connectionSize load.actualCall text.length ∧
  ∀ i (hi : i < text.length), byte (relativeAddress load.actualCall i) = text[i].toBitVec

/-- Fixed public machine history, a constant retire charge and an event
cost depending only on the architectural observation. -/
def duration (retireCost : Nat) (eventCost : TraceEvent → Nat) (trace : List TraceEvent) : Nat :=
  trace.length * retireCost + (trace.map eventCost).sum

end Quic.RTTSample.Registered
