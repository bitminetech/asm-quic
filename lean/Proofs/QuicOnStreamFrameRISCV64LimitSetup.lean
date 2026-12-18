import Proofs.QuicOnStreamFrameLocal
import Proofs.QuicOnStreamFrameRISCV64Guard
import Proofs.QuicOnStreamFrameLimitWords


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

theorem limit_target (e : Loaded load a) :
    (buffers a).entry + BitVec.ofNat 64 112 + sign_extend (m := 64) (-224 : BitVec 21) = (buffers a).limitsEntry := by
  have h := call_target e e.link.limits (-112) (by decide +kernel)
  rw [BitVec.add_assoc]
  exact h.trans e.located.limits.symm

theorem limit_aligned (e : Loaded load a) : a.b.limitsEntry.toNat % 4 = 0 := by
  exact e.aligned (body .linuxRV a.b .limits) (List.getElem_mem _)

theorem Framed.requestSame (e : Loaded load a) (f : Framed a s) :
    InputSame a.b (bytes a s) (original a) :=
  fun v h => f.2 v (e.geometry.eventProtected h)

structure Limiting (a : Invocation) (m : Bytes) (s : RAMMachine) : Prop where
  frame : Framed a s
  view : View (buffers a) (bytes a s) m
  spill : Spill (saveBase (buffers a)) (saved a) (bytes a s)
  sp : HasWord s 2 (a.b.childSP .linuxRV)
  state : HasWord s 9 a.b.state
  output : HasWord s 20 a.b.output
  inputAddr : HasWord s 18 a.b.request
  payload : HasWord s 19 a.b.data
  offset : HasWord s 21 (first a.input)
  stop : HasWord s 22 (Registered.stop a.input)
  pc : s.regs.get? .PC = some a.b.limitsEntry
  link : s.regs.get? .x1 = some (a.b.limitsResume .linuxRV)
  slot : HasWord s 10 (pointer a.input)
  owner : HasWord s 11 (connection a.input)
  receive : HasWord s 12 (a.b.limitArgs .linuxRV)
  dest : HasWord s 13 (a.b.output)
  stream : HasWord s 23 (selected a.input)
  ptr : HasWord s 24 (pointer a.input)
  offsetWord : wordAt (bytes a s) (a.b.output+8) = wordAt m (a.b.output+8)
  staged : Staged a.input .linuxRV (bytes a s)

end Quic.OnStreamFrame.RISCV64
