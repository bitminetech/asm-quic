import Expected.QuicPut24Contract
import Requirements.QuicCCLost

namespace Quic.CCLost.Registered

open Quic.Put24.Contract

structure Site where
  distance : Nat
  call : List UInt8
  continuation : List UInt8

def incoming : Profile → Site
  | .linuxX86 | .windowsX86 | .macosX86 =>
    ⟨0xad, [0xe8, 0xa8, 0x00, 0x00, 0x00], [0x48, 0x83, 0x7c, 0x24, 0x60, 0x00]⟩
  | .linuxArm | .windowsArm | .macosArm =>
    ⟨0xe0, [0x38, 0x00, 0x00, 0x94], [0xe9, 0x53, 0x40, 0xf9]⟩
  | .linuxRV =>
    ⟨0xd2, [0xef, 0x00, 0x20, 0x0d], [0xca, 0x72]⟩

def terminalPadding : List UInt8 := [0x01, 0x00]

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

/-- These two explicitly public decisions determine the conditional trace.
The window decision is observable only when the epoch advances. -/
def PublicDecisions (a b : CongestionState) (sentA sentB : Word) : Prop :=
  (newEpoch a sentA ↔ newEpoch b sentB) ∧
  (newEpoch a sentA → (a.window.toNat / 2 < minimumWindow ↔ b.window.toNat / 2 < minimumWindow))

/-- Fixed public machine history, a constant retire charge and an event
cost depending only on the architectural observation. -/
def duration (retireCost : Nat) (eventCost : TraceEvent → Nat) (trace : List TraceEvent) : Nat :=
  trace.length * retireCost + (trace.map eventCost).sum

end Quic.CCLost.Registered
