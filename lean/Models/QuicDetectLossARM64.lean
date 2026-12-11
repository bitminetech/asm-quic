import Arm64.Trusted.ISA.Semantics
import Expected.QuicDetectLossArtifact

namespace Quic.DetectLoss.ARM64

open Arm64
open Expected (MachineEvent Word)

def words : List (BitVec 32) :=
  let bytes := Artifact.armImage
  (List.range (bytes.length / 4)).map fun i =>
    bytes[4 * i + 3]!.toBitVec ++ bytes[4 * i + 2]!.toBitVec ++
    bytes[4 * i + 1]!.toBitVec ++ bytes[4 * i]!.toBitVec

def program (base : Word) : Program := Program.ofWords base words

def instructionAddress (base : Word) (index : Nat) : Word :=
  base + BitVec.ofNat 64 (4 * index)

def HasImage (base : Word) (memory : Memory) : Prop :=
  ∀ index : Fin words.length,
    let a := instructionAddress base index
    a.toNat % 4 = 0 ∧ memory.canExec a 4 = true ∧ memory.read32 a = words[index]

def observe (s : State) (i : Instr) : List MachineEvent :=
  .fetch s.pc 4 :: match i with
    | .ldr .W64 .X64 false _ (.Offset r offset) => [.read (s.readReg64 r + offset) 8]
    | .str .X64 _ (.Offset r offset) => [.write (s.readReg64 r + offset) 8]
    | .stp .W64 _ _ (.PreIndex r offset) | .stp .W64 _ _ (.Offset r offset) =>
      [.write (s.readReg64 r + offset) 16]
    | .ldp .W64 _ _ _ (.Offset r offset) => [.read (s.readReg64 r + offset) 16]
    | .ldp .W64 _ _ _ (.PostIndex r _) => [.read (s.readReg64 r) 16]
    | _ => []

/-- Instructions retire through the pinned Arm semantics and executable memory. -/
inductive Fetched (p : Program) : State → List MachineEvent → State → Prop where
  | done (s : State) : Fetched p s [] s
  | next {s t : State} {i : Instr} {tail : List MachineEvent}
      (running : s.status = .Running)
      (fetch : p.fetchMem s.mem s.pc = some i)
      (rest : Fetched p (p.evalInst i s) tail t) :
      Fetched p s (observe s i ++ tail) t

end Quic.DetectLoss.ARM64
