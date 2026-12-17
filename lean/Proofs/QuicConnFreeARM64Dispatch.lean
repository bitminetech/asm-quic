import Proofs.QuicConnFreeARM64Successor
import Proofs.QuicConnFreeARM64Fetch
import Proofs.QuicConnFreeARM64Bound
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicConnFreeFence

namespace Quic.ConnFree.ARM64

open Arm64
open Quic.Baseline Quic.ConnFree.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {m : Bytes} {off i : Nat}
open Quic.StreamFree (shape)
open Quic.HeapAlloc (Heap)

variable {j : Nat}

theorem dispatch (e : Loaded load a) (h : ReadNext a m s i j)
    (valid : i < a.input.layout.streams) :
    ∃ t, Runs a ((streamCall (buffers a) a.input.layout i).drop 3) s t ∧
      ChildStart a m t ∧ reg t 20 = BitVec.ofNat 64 j ∧
      readLE (bytes t.mem) (outputCell (buffers a)).toNat 8 = a.input.layout.base.slot i := by
  have c := h.control
  have decode {b : Bytes} (word : wordAt b (outputCell (buffers a)) =
      BitVec.ofNat 64 (a.input.layout.base.slot i)) :
      readLE b (outputCell (buffers a)).toNat 8 = a.input.layout.base.slot i := by
    have small : readLE b (outputCell (buffers a)).toNat 8 < 2^64 :=
      Quic.StreamDropRx.readLE_bound _ _ _
    have seen := congrArg BitVec.toNat word
    unfold wordAt at seen
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at seen
    exact seen.trans ((a.input.arena e.geometry).slot_word valid)
  have p0 : At a s 256 := c.atPC h.pc
  let u1 := op9101a3e1 s
  have r0 := site64 e p0
  have p1 : At a u1 260 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  let u2 := opaa1b03e0 u1
  have r1 := site65 e p1
  have p2 : At a u2 264 := by
    refine ⟨?_,c.live,c.frame⟩
    change u1.pc + 4 = _
    rw [p1.pc,BitVec.add_assoc]
    rfl
  let u3 := op94000716 u2
  have target : u2.pc+7256 = (buffers a).streamEntry := by
    rw [p2.pc]; exact stream_target e
  have ret : u2.pc + 4 = (streamArgs (buffers a)).ret := by
    rw [p2.pc,BitVec.add_assoc]; rfl
  have r2 := site66 e p2
  have held : Held a m u3 := ⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,
    c.reserved,c.state,c.conn⟩
  refine ⟨u3,?_,⟨held,target,c.state,congrArg (·+104) c.sp,c.sp,ret⟩,h.link,decode h.offset⟩
  exact (r0.append r1).append r2

end Quic.ConnFree.ARM64
