import Expected.QuicMayElicitContract
import Expected.QuicMayElicitARM64Frame

namespace Quic.MayElicit.ARM64Frame

open Arm64 Quic.Put24.Contract Resources Contract
open Quic.RingFree.ARM64 (CountedSteps)

def observeGate (s : State) (i : Instr) : List Event :=
  let pair (mode : Access) (a : Word) : List Event := [⟨mode, a, 8⟩, ⟨mode, a + 8, 8⟩]
  ⟨.fetch, s.pc, 4⟩ :: match i with
  | .stp .W64 _ _ (.PreIndex r off) | .stp .W64 _ _ (.Offset r off) =>
      pair .write (s.readReg64 r + off)
  | .ldp .W64 _ _ _ (.PostIndex r _) => pair .read (s.readReg64 r)
  | .ldp .W64 _ _ _ (.Offset r off) => pair .read (s.readReg64 r + off)
  | .ldr .W64 .X64 _ _ (.Offset r off) => [⟨.read, s.readReg64 r + off, 8⟩]
  | .str .X64 _ (.Offset r off) => [⟨.write, s.readReg64 r + off, 8⟩]
  | _ => []

def Retired (base : Word) (i : Instr) (s t : State) : Prop :=
  Step (program base) s t ∧ (program base).fetchMem s.mem s.pc = some i

inductive Logged (base : Word) : State → Observations → State → Prop
  | done (s : State) : Logged base s [] s
  | next {s t u i obs} (one : Retired base i s t) (rest : Logged base t obs u) :
      Logged base s (some (observeGate s i) :: obs) u

def gateKey (s : State) (base ring : Word) : Key :=
  ⟨fun
    | .gate => base
    | .stack => frameBase s
    | .conn => reg s 0
    | .packet => reg s 1
    | .space => reg s 2
    | .needs => reg s 3
    | .output => reg s 4
    | .ring => ring,
    reg s 30⟩

def expectedBlock (key : Key) (rows : List Row) : Observations :=
  rows.map fun row => some ((row.spans .linuxArm .gate).map (Span.event key))

end Quic.MayElicit.ARM64Frame
