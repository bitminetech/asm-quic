import Proofs.QuicDerTimeRISCV64Resumed
import Proofs.QuicDerTimeIteration

noncomputable section
namespace Quic.DerTime.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


structure Cursor (a : Invocation) (s : RAMMachine) (n i : Nat) : Prop where
  pos : HasWord s 9 (position a.b n i)
  width : HasWord s 18 (BitVec.ofNat 64 (count n i))
  ptr : HasWord s 19 (a.b.field .linuxRV i)
  stop : HasWord s 20 (a.b.stage .linuxRV + 64)
  tag : HasWord s 21 (BitVec.ofNat 64 a.input.tag.toNat)
  out : HasWord s 22 a.b.output

structure Iteration (a : Invocation) (s : RAMMachine) (n i off : Nat) : Prop where
  cursor : Cursor a s n i
  bank : Bank a (bytes a s)
  parsed : Parsed .linuxRV a.b a.input n i (bytes a s)
  pc : s.regs.get? .PC = some (address a.b.entry off)
  frame : Framed a s
  stack : HasWord s 2 (frameBase a.b)

theorem Cursor.resume {n i : Nat} (h : Cursor a s n i) (r : Resumed a s t n i) :
    Cursor a t n i := by
  constructor
  · exact (r.kept .x9 (by simp [ScratchRegister])).symm.trans h.pos
  · exact (r.kept .x18 (by simp [ScratchRegister])).symm.trans h.width
  · exact (r.kept .x19 (by simp [ScratchRegister])).symm.trans h.ptr
  · exact (r.kept .x20 (by simp [ScratchRegister])).symm.trans h.stop
  · exact (r.kept .x21 (by simp [ScratchRegister])).symm.trans h.tag
  · exact (r.kept .x22 (by simp [ScratchRegister])).symm.trans h.out

end Quic.DerTime.RISCV64
