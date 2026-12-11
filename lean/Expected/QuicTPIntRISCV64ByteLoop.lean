import Expected.QuicTPIntRISCV64ByteCopy

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

inductive CopyPath (exec : instruction → SailM ExecutionResult) :
    RAMMachine → Nat → RAMMachine → Prop where
  | done (s : RAMMachine) : CopyPath exec s 0 s
  | step {s t u : RAMMachine} {n : Nat}
      (retired : (retireFetched exec).run s = .ok true t)
      (rest : CopyPath exec t n u) : CopyPath exec s (n+1) u

structure ByteLoopData where
  dst : Address
  src : Address
  wire : List (BitVec 8)
  physical : Nat → Address

def byteLoopData (v : ByteLoopData) (j : Nat) : ByteCopyData :=
  ⟨v.dst + BitVec.ofNat 64 j, v.src + BitVec.ofNat 64 j,
   BitVec.ofNat 64 (v.wire.length-j), v.physical j, v.wire[j]!⟩

def byteLoopState (s : RAMMachine) (base : Address) (stage : Fin 4) (v : ByteLoopData) :
    Nat → RAMMachine
  | 0 => s
  | j+1 => byteState (byteLoopState s base stage v j) base stage (byteLoopData v j) 7

def byteLoopImage (s : RAMMachine) (v : ByteLoopData) : Nat → RAMMachine
  | 0 => s
  | j+1 => patchRAM (byteLoopImage s v j) (v.physical j) v.wire[j]!

structure ByteLoopEntry (s : RAMMachine) (base : Address) (stage : Fin 4) (v : ByteLoopData) : Prop where
  iteration : ∀ j < v.wire.length, ByteCopyEntry (byteLoopState s base stage v j) base stage (byteLoopData v j)
  done : ByteExitEntry (byteLoopState s base stage v v.wire.length) base stage

def ByteLoopExpected : Prop :=
  ∀ s base stage v, ByteLoopEntry s base stage v →
    let head := byteLoopState s base stage v v.wire.length
    let t := byteExit head base stage
    CopyPath executeByteCopy s (7*v.wire.length+1) t ∧
    t.mem = (byteLoopImage s v v.wire.length).mem ∧
    t.regs.get? .PC = some (bytePC base stage 7) ∧
    (∀ r : Register, r ≠ .PC → r ≠ .nextPC → r ≠ .x10 → r ≠ .x11 → r ≠ .x12 →
      r ≠ .x15 → t.regs.get? r = s.regs.get? r) ∧
    ∀ p, (∀ j < v.wire.length, p ≠ (v.physical j).toNat) → t.mem[p]? = s.mem[p]?

end Quic.TPInt.RISCV64
