import Expected.QuicPut24Contract

namespace Quic.Vput2.Contract

open Quic.Baseline

-- Shared OS/ISA profile, image slide, and baseline evidence vocabulary.
open Quic.Put24.Contract

def steps : Profile → Nat
  | .linuxArm | .windowsArm | .macosArm => 7
  | .linuxRV => 7
  | _ => 8

def textSize : Profile → Nat
  | .linuxX86 | .windowsX86 | .macosX86 => 19
  | .linuxArm | .windowsArm | .macosArm => 28
  | .linuxRV => 24

def fetches (p : Profile) (base : Address) : List Event :=
  let sites : List (Nat × Nat) := match p with
    | .linuxX86 | .windowsX86 | .macosX86 =>
      [(0,3),(3,2),(5,3),(8,3),(11,2),(13,3),(16,2),(18,1)]
    | .linuxArm | .windowsArm | .macosArm =>
      [(0,4),(4,4),(8,4),(12,4),(16,4),(20,4),(24,4)]
    | .linuxRV =>
      [(0,4),(2,2),(4,2),(6,2),(8,2),(10,2),(12,2),(14,2),(16,2),
       (18,2),(20,4)]
  sites.map (fun (offset, width) => ⟨.fetch, base + BitVec.ofNat 64 offset, width⟩)

def dataAccesses (p : Profile) (k : Public) : List Event :=
  let accessed := [⟨Access.read, k.input, 8⟩, ⟨Access.write, k.output, 1⟩,
    ⟨Access.write, k.output + 1, 1⟩]
  if p.stack = 8 then accessed ++ [⟨.read, k.stack, 8⟩] else accessed

def Footprint (p : Profile) (key : Public) : Prop :=
  (∀ e ∈ Quic.Vput2.Contract.fetches p key.entry, Fits ⟨key.entry, textSize p⟩ e) ∧
  ∀ e ∈ Quic.Vput2.Contract.dataAccesses p key, match e.kind with
    | .read => Fits ⟨key.input, 8⟩ e ∨ Fits ⟨key.stack, p.stack⟩ e
    | .write => Fits ⟨key.output, 8⟩ e
    | .fetch => False

def duration (timing : Timing) (env : timing.Environment) (p : Profile) (key : Public) : Nat :=
  steps p * timing.retireCost env +
    ((Quic.Vput2.Contract.fetches p key.entry ++ Quic.Vput2.Contract.dataAccesses p key).map (timing.cost env)).sum

end Quic.Vput2.Contract
