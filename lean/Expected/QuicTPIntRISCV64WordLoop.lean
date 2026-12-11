import Expected.QuicTPIntRISCV64WordCopy
import Expected.QuicTPIntRISCV64ByteLoop

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

structure WordLoopData where
  dst : Address
  src : Address
  chunks : List Address
  tail : Nat
  physical : Nat → Address

def wordLoopData (v : WordLoopData) (j : Nat) : WordCopyData :=
  ⟨v.dst + BitVec.ofNat 64 (8*j), v.src + BitVec.ofNat 64 (8*j),
   BitVec.ofNat 64 (8*(v.chunks.length-j)+v.tail), v.physical j, v.chunks[j]!⟩

def wordLoopState (s : RAMMachine) (base : Address) (stage : Fin 4) (v : WordLoopData) :
    Nat → RAMMachine
  | 0 => s
  | j+1 => wordState (wordLoopState s base stage v j) base stage (wordLoopData v j) 7

def wordLoopImage (s : RAMMachine) (v : WordLoopData) : Nat → RAMMachine
  | 0 => s
  | j+1 => patchWord (wordLoopImage s v j) (v.physical j) v.chunks[j]!

structure WordLoopEntry (s : RAMMachine) (base : Address) (stage : Fin 4) (v : WordLoopData) : Prop where
  iteration : ∀ j < v.chunks.length, WordCopyEntry (wordLoopState s base stage v j) base stage (wordLoopData v j)
  done : WordExitEntry (wordLoopState s base stage v v.chunks.length) base stage (BitVec.ofNat 64 v.tail)

def WordLoopExpected : Prop :=
  ∀ s base stage v, WordLoopEntry s base stage v →
    let head := wordLoopState s base stage v v.chunks.length
    let t := wordExit head base stage
    CopyPath executeWordCopy s (7*v.chunks.length+1) t ∧
    t.mem = (wordLoopImage s v v.chunks.length).mem ∧
    t.regs.get? .PC = some (wordPC base stage 7) ∧
    (∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
      r ≠ .x15 → t.regs.get? r = s.regs.get? r) ∧
    ∀ p, (∀ j < v.chunks.length, ∀ b < 8, p ≠ (v.physical j + BitVec.ofNat 64 b).toNat) → t.mem[p]? = s.mem[p]?

end Quic.TPInt.RISCV64
