import Proofs.QuicConnFreeX86Test
import Proofs.QuicConnFreeX86Fetch
import Proofs.QuicConnFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicConnFreeFence

namespace Quic.ConnFree.X86_64

open X86
open Quic.Baseline Quic.ConnFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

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
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 48)
    (read : readLE m (a.input.layout.conn + 2192) 8 = a.input.fields.ring) :
    ∃ t, Runs a ((ringTest (buffers a) a.input.layout).take 1) s t ∧ Control a m t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 55 ∧ Ring a t := by
  have fit : a.input.layout.conn + 2192 + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.conn + 2520 ≤ (buffers a).extent := a.input.room.connection
    omega
  have p0 := c.atPC (off := 48) pc
  have small : a.input.fields.ring < 2^64 := by rw [← read]; exact Quic.StreamDropRx.readLE_bound _ _ _
  let u1 : Cpu := {s with regs := {s.regs with r13 := s.mem.readSize .q (s.regs.rbx+2192)}, rip := s.rip+7}
  have loc : s.regs.rbx + 2192 = ptr (buffers a) (a.input.layout.conn + 2192) := by
    rw [c.conn]; exact ptr_add _ _ 2192
  have value : u1.regs.r13 = BitVec.ofNat 64 a.input.fields.ring := by
    change s.mem.readSize .q (s.regs.rbx + 2192) = _
    rw [loc,c.read e fit,read]
  have r0 := site15 e p0
  have p1 : At a u1 55 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 7 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  refine ⟨u1,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.conn⟩,p1.pc,value,small⟩
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at r0; erw [p0.pc,c.conn] at r0
  exact r0

theorem load_capacity (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 60) (ring : Ring a s)
    (read : readLE m (a.input.layout.conn + 2200) 8 = a.input.fields.capacity) :
    ∃ t, Runs a ((historyTest (buffers a) a.input.layout a.input.fields.descriptor).take 1) s t ∧ Control a m t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 67 ∧ Ring a t ∧ t.regs.rax = BitVec.ofNat 64 a.input.fields.capacity := by
  have fit : a.input.layout.conn + 2200 + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.conn + 2520 ≤ (buffers a).extent := a.input.room.connection
    omega
  have p0 := c.atPC (off := 60) pc
  let u1 : Cpu := {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbx+2200)}, rip := s.rip+7}
  have loc : s.regs.rbx + 2200 = ptr (buffers a) (a.input.layout.conn + 2200) := by
    rw [c.conn]; exact ptr_add _ _ 2200
  have value : u1.regs.rax = BitVec.ofNat 64 a.input.fields.capacity := by
    change s.mem.readSize .q (s.regs.rbx + 2200) = _
    rw [loc,c.read e fit,read]
  have r0 := site18 e p0
  have p1 : At a u1 67 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 7 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  refine ⟨u1,?_,⟨c.frame,c.view,c.spill,c.live,c.ambient,c.sp,c.state,c.conn⟩,p1.pc,⟨ring.1,ring.2⟩,value⟩
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at r0; erw [p0.pc,c.conn] at r0
  exact r0

end Quic.ConnFree.X86_64
