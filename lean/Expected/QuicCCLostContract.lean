import Expected.QuicPut24Contract
import Requirements.QuicCCLost

namespace Quic.CCLost.Registered

open Quic.Put24.Contract

structure Site where
  distance : Nat
  call : List UInt8
  continuation : List UInt8

def linkedEntry : Profile → Word
  | .linuxX86 => 0x23fb80
  | .windowsX86 => 0x14001b540
  | .macosX86 => 0x100011250
  | .linuxArm => 0x24f8b0
  | .windowsArm => 0x1400194c0
  | .macosArm => 0x1000105d0
  | .linuxRV => 0x54650

def incoming : Profile → Site
  | .linuxX86 | .windowsX86 | .macosX86 =>
    ⟨139, [0xe8, 0x86, 0x00, 0x00, 0x00], [0x48, 0x83, 0xc4, 0x48]⟩
  | .linuxArm | .windowsArm | .macosArm =>
    ⟨188, [0x2f, 0x00, 0x00, 0x94], [0xfb, 0x73, 0x45, 0xa9]⟩
  | .linuxRV => ⟨166, [0xef, 0x00, 0x60, 0x0a], [0x82, 0x60]⟩

def terminalPadding : List UInt8 := [0x01, 0x00]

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
