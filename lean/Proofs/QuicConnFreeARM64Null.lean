import Proofs.QuicConnFreeARM64Ring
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

theorem test_ring (e : Loaded load a) (c : Control a m s) (ring : Ring a s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 64) :
    ∃ t, Runs a ((ringTest (buffers a) a.input.layout).drop 1) s t ∧ Control a m t ∧
      Ring a t ∧
      (if a.input.fields.ring = 0 then t.pc = (buffers a).entry + BitVec.ofNat 64 124 else t.pc = (buffers a).entry + BitVec.ofNat 64 68) := by
  have p0 := c.atPC (off := 64) pc
  have eq := null_word ring.2
  have run := site16 e p0
  simp only [observe] at run
  refine ⟨_,run,?_⟩
  unfold opb40001f6
  have test : (reg s 22 == 0#64) = true ↔ a.input.fields.ring = 0 := by
    rw [beq_iff_eq,ring.1]; exact eq
  simp only [test]
  split
  · refine ⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.conn⟩,⟨ring.1,ring.2⟩,?_⟩
    change s.pc + 60 = _
    rw [pc,BitVec.add_assoc]; rfl
  · refine ⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.conn⟩,⟨ring.1,ring.2⟩,?_⟩
    change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]; rfl

theorem test_history (e : Loaded load a) (c : Control a m s) (ring : Ring a s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 84)
    (arg : reg s 0 = BitVec.ofNat 64 a.input.fields.history) (small : a.input.fields.history < 2^64) :
    ∃ t, Runs a ((historyTest (buffers a) a.input.layout a.input.fields.descriptor).drop 4) s t ∧ Control a m t ∧
      Ring a t ∧  reg t 0 = BitVec.ofNat 64 a.input.fields.history ∧
      (if a.input.fields.history = 0 then t.pc = (buffers a).entry + BitVec.ofNat 64 104 else t.pc = (buffers a).entry + BitVec.ofNat 64 88) := by
  have p0 := c.atPC (off := 84) pc
  have eq := null_word small
  have run := site21 e p0
  simp only [observe] at run
  refine ⟨_,run,?_⟩
  unfold opb40000a0
  have test : (reg s 0 == 0#64) = true ↔ a.input.fields.history = 0 := by
    rw [beq_iff_eq,arg]; exact eq
  simp only [test]
  split
  · refine ⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.conn⟩,⟨ring.1,ring.2⟩,arg,?_⟩
    change s.pc + 20 = _
    rw [pc,BitVec.add_assoc]; rfl
  · refine ⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.conn⟩,⟨ring.1,ring.2⟩,arg,?_⟩
    change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]; rfl

end Quic.ConnFree.ARM64
