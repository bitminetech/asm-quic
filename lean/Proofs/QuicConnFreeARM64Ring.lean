import Proofs.QuicConnFreeARM64Test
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

theorem scale (v : Nat) : BitVec.ofNat 64 v <<< 7 = BitVec.ofNat 64 (128 * v) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow, Nat.mul_comm, BitVec.ofNat_mul]
  rfl

theorem null_word {n : Nat} (small : n < 2^64) :
    BitVec.ofNat 64 n = 0 ↔ n = 0 := by
  constructor
  · intro eq
    have val := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt small] at val
    exact val
  · rintro rfl; rfl

theorem load_ring (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 60)
    (read : readLE m (a.input.layout.conn + 2192) 8 = a.input.fields.ring) :
    ∃ t, Runs a ((ringTest (buffers a) a.input.layout).take 1) s t ∧ Control a m t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 64 ∧ Ring a t := by
  have fit : a.input.layout.conn + 2192 + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.conn + 2520 ≤ (buffers a).extent := a.input.room.connection
    omega
  have p0 := c.atPC (off := 60) pc
  have small : a.input.fields.ring < 2^64 := by rw [← read]; exact Quic.StreamDropRx.readLE_bound _ _ _
  let u1 := opf9444a76 s
  have loc : reg s 19 + 2192 = ptr (buffers a) (a.input.layout.conn + 2192) := by
    rw [c.conn]; exact ptr_add _ _ 2192
  have value : reg u1 22 = BitVec.ofNat 64 a.input.fields.ring := by
    change s.mem.read64 (reg s 19 + 2192) = _
    rw [loc,c.read e fit,read]
  have r0 := site15 e p0 (by rw [loc]; exact c.frame.read e _ _ (.inl (e.geometry.state fit (by decide))))
  have p1 : At a u1 64 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  refine ⟨u1,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.conn⟩,p1.pc,value,small⟩
  simp only [observe,c.conn] at r0
  exact r0

theorem load_capacity (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 68) (ring : Ring a s)
    (read : readLE m (a.input.layout.conn + 2200) 8 = a.input.fields.capacity) :
    ∃ t, Runs a ((historyTest (buffers a) a.input.layout a.input.fields.descriptor).take 1) s t ∧ Control a m t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 72 ∧ Ring a t ∧ reg t 9 = BitVec.ofNat 64 a.input.fields.capacity := by
  have fit : a.input.layout.conn + 2200 + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.conn + 2520 ≤ (buffers a).extent := a.input.room.connection
    omega
  have p0 := c.atPC (off := 68) pc
  let u1 := opf9444e69 s
  have loc : reg s 19 + 2200 = ptr (buffers a) (a.input.layout.conn + 2200) := by
    rw [c.conn]; exact ptr_add _ _ 2200
  have value : reg u1 9 = BitVec.ofNat 64 a.input.fields.capacity := by
    change s.mem.read64 (reg s 19 + 2200) = _
    rw [loc,c.read e fit,read]
  have r0 := site17 e p0 (by rw [loc]; exact c.frame.read e _ _ (.inl (e.geometry.state fit (by decide))))
  have p1 : At a u1 72 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  refine ⟨u1,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.conn⟩,p1.pc,⟨ring.1,ring.2⟩,value⟩
  simp only [observe,c.conn] at r0
  exact r0

end Quic.ConnFree.ARM64
