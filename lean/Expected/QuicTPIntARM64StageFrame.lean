import Expected.QuicTPIntARM64Stage

namespace Quic.TPInt.ARM64

open Arm64
open Linked (Word)

def InSpan (a p : Word) (n : Nat) : Prop := ∃ i, i < n ∧ a = copyAt p i

def stageMem (s : State) (wire : List UInt8) : Memory :=
  stageWireMemory (ptr s 0) (writerResultMemory s) wire

def StageFrameExpected : Prop :=
  ∀ (s : State) (wire : List UInt8),
    (∀ a n, (stageMem s wire).canWrite a n = s.mem.canWrite a n) ∧
    (∀ a n, s.mem.canRead a n = true → (stageMem s wire).canRead a n = true) ∧
    (∀ a, ¬ InSpan a (s.sp + 32) 40 → ¬ InSpan a (ptr s 0) wire.length →
      (stageMem s wire).cells a = s.mem.cells a)

def StageBytesExpected : Prop :=
  ∀ (m : Memory) (out : Word) (wire : List UInt8), wire.length ≤ 24 →
    ∀ i (h : i < wire.length),
      (stageWireMemory out m wire).read8 (copyAt out i) = wire[i].toBitVec

end Quic.TPInt.ARM64
