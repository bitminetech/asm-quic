import Expected.QuicTPIntRISCV64WordTrace

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Vput.RISCV64 (Observation)

inductive ObservedPath (exec : instruction → SailM ExecutionResult) :
    RAMMachine → List Observation → RAMMachine → Prop where
  | done (m : RAMMachine) : ObservedPath exec m [] m
  | next {s t u : RAMMachine} {head tail : List Observation}
      (first : (observeRetire exec).run s = .ok (some head) t)
      (rest : ObservedPath exec t tail u) :
      ObservedPath exec s (head ++ tail) u

def byteIterationEvents (base : Address) (stage : Fin 4) (v : ByteCopyData) :=
  (List.finRange 7).flatMap (byteEvents base stage v)

def wordIterationEvents (base : Address) (stage : Fin 4) (v : WordCopyData) :=
  (List.finRange 7).flatMap (wordEvents base stage v)

def byteLoopEvents (base : Address) (stage : Fin 4) (v : ByteLoopData) :=
  ((List.range v.wire.length).flatMap (fun j => byteIterationEvents base stage (byteLoopData v j))) ++
    [.fetch (bytePC base stage 0)]

def wordLoopEvents (base : Address) (stage : Fin 4) (v : WordLoopData) :=
  ((List.range v.chunks.length).flatMap (fun j => wordIterationEvents base stage (wordLoopData v j))) ++
    [.fetch (wordPC base stage 0)]

def LoopTraceExpected : Prop :=
  (∀ s base stage v, ByteLoopEntry s base stage v →
    ObservedPath executeByteCopy s (byteLoopEvents base stage v)
      (byteExit (byteLoopState s base stage v v.wire.length) base stage)) ∧
  (∀ s base stage v, WordLoopEntry s base stage v →
    ObservedPath executeWordCopy s (wordLoopEvents base stage v)
      (wordExit (wordLoopState s base stage v v.chunks.length) base stage))

end Quic.TPInt.RISCV64
