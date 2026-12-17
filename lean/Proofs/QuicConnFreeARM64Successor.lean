import Proofs.QuicConnFreeARM64ChildLoaded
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

structure ReadNext (a : Invocation os) (m : Bytes) (s : State) (i j : Nat) : Prop where
  control : Control a m s
  pc : s.pc = (buffers a).entry + BitVec.ofNat 64 256
  offset : wordAt (bytes s.mem) (outputCell (buffers a)) = BitVec.ofNat 64 (a.input.layout.base.slot i)
  link : reg s 20 = (BitVec.ofNat 64 j)
  slot : reg s 0 = (ptr (buffers a) (a.input.layout.base.slot i))

theorem read_next (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 244) (value : s.mem.read64 (outputCell (buffers a)) = (BitVec.ofNat 64 (a.input.layout.base.slot i)))
    (valid : i < a.input.layout.streams)
    (link : readLE m (a.input.layout.base.next i) 8 = j) :
    ∃ t, Runs a ((streamCall (buffers a) a.input.layout i).take 3) s t ∧ ReadNext a m t i j := by
  have fit : a.input.layout.base.next i + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.base.slot i + 352 ≤ (buffers a).extent := a.input.room.slot i valid
    unfold StreamFree.Layout.next; omega
  have p61 : At a s 244 := c.atPC pc
  let u62 := opf94037e0 s
  have r61 := site61 e p61 (aligned_sp e c.sp) (by
    rw [c.sp]
    exact c.frame.read e _ _ (.inr (.inr (outputCell_fit e).read)))
  have p62 : At a u62 248 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p61.pc,BitVec.add_assoc]
    rfl
  let u63 := op8b000360 u62
  have r62 := site62 e p62
  have p63 : At a u63 252 := by
    refine ⟨?_,c.live,c.frame⟩
    change u62.pc + 4 = _
    rw [p62.pc,BitVec.add_assoc]
    rfl
  let u64 := opf9400c14 u63
  have base : reg u63 0 = ptr (buffers a) (a.input.layout.base.slot i) := by
    change reg s 27 + s.mem.read64 (s.sp+104) = _
    rw [c.state,c.sp]
    exact congrArg ((buffers a).state + ·) value
  have field : reg u63 0 + 24 = ptr (buffers a) (a.input.layout.base.next i) := by
    rw [base]
    exact ptr_add _ _ 24
  have r63 := site63 e p63 (by
    rw [field]
    exact p63.frame.read e _ _ (.inl (e.geometry.state fit (by decide))))
  have seen : reg u64 20 = BitVec.ofNat 64 j := by
    change s.mem.read64 (reg u63 0 + 24) = _
    rw [field,c.read e fit,link]
  have offset := (read_word s.mem _ (outputCell_fit e).fit).symm.trans value
  refine ⟨u64,?_,⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.conn⟩,?_,offset,seen,base⟩
  · have path := ((r61.append r62).append r63)
    simp only [observe,c.sp,base,List.cons_append,List.nil_append] at path
    exact path
  · change u63.pc + 4 = _
    rw [p63.pc,BitVec.add_assoc]
    rfl

end Quic.ConnFree.ARM64
