import Proofs.QuicOnStreamFramePacked
import Proofs.QuicOnStreamFrameRISCV64Clip

noncomputable section
namespace Quic.OnStreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

structure PackedState (a : Invocation) (m : Bytes) (s : RAMMachine) : Prop where
  base : Epilogue a m s
  pc : s.regs.get? .PC = some (address (buffers a).entry 156)
  state : HasWord s 9 a.b.state
  output : HasWord s 20 a.b.output
  payload : HasWord s 19 a.b.data
  savedInputAddr : HasWord s 18 a.b.request
  savedOffset : HasWord s 21 (first a.input)
  savedStop : HasWord s 22 (Registered.stop a.input)
  savedSlot : HasWord s 23 (selected a.input)
  savedPtr : HasWord s 24 (pointer a.input)
  slot : wordAt (bytes a s) (a.b.output+8) = selected a.input
  args : Packed a.input .linuxRV (bytes a s)

theorem subReg (s : RAMMachine) (lhs rhs : regidx) (rd : Nat) (x y : Address)
    (known : ValidReg rd)
    (left : (rX_bits lhs).run s = .ok x s) (right : (rX_bits rhs).run s = .ok y s) :
    (execute_RTYPE rhs lhs (r (BitVec.ofNat 5 rd)) .SUB).run s =
      .ok (.Retire_Success ()) (put s (xreg rd) (word rd (x-y))) := by
  simp only [execute_RTYPE, run_bind, left, right, run_pure]
  erw [xregWrite _ rd known _]
  rfl

theorem one_sub {a : Invocation} {load : Load .linuxRV} (entry : Loaded load a)
    {s : RAMMachine} {off lhs rhs dst : Nat} (h : At (a := a) load s off) (site : off ∈ rvSites)
    (leftKnown : ReadableReg lhs) (rightKnown : ReadableReg rhs) (writes : WritesReg dst) (allow : duringCall (xreg dst))
    (x y : Address) (left : HasWord s lhs x) (right : HasWord s rhs y)
    (encoding : Quic.HeapFree.RISCV64.expand (expand (instructionAt off)) = .RTYPE (r (BitVec.ofNat 5 rhs), r (BitVec.ofNat 5 lhs),
      r (BitVec.ofNat 5 dst), .SUB)) :
    let t := regStep load.actualEntry off s dst (x-y)
    Runs a [observe (address load.actualEntry off) off s] s t ∧
      At (a := a) load t (off + instructionWidth off) := by
  apply one_reg entry h site writes _ (Or.inl allow)
  unfold executeLeaf
  rw [encoding]
  exact subReg _ _ _ dst x y writes
    (stage_reads _ _ lhs _ leftKnown left) (stage_reads _ _ rhs _ rightKnown right)



end Quic.OnStreamFrame.RISCV64
