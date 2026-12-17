import Proofs.QuicStreamFreeARM64Control
import Proofs.QuicStreamFreeARM64Fetch
import Proofs.QuicStreamFreeARM64Bound
import Proofs.QuicStreamAdvanceARM64Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.ARM64

open Arm64
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {m : Bytes} {q : Address}

theorem send_test (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 68)
    (value : BitVec.ofNat 64 (readLE m (a.input.layout.stream + 72) 8) = q) :
    ∃ t, Runs a (sendTest (buffers a) a.input.layout) s t ∧ Control a m t ∧
      reg t 0 = q ∧ t.pc = (buffers a).entry + BitVec.ofNat 64 (if q = 0 then 108 else 76) := by
  have fit : a.input.layout.stream + 72 + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.stream + 352 ≤ (buffers a).extent := a.input.room.stream
    omega
  have field : reg s 20 + 72 = ptr (buffers a) (a.input.layout.stream + 72) := by
    rw [c.stream]
    exact ptr_add _ _ 72
  have first : At a s 68 := c.atPC pc
  let u := opf9402680 s
  have read : reg u 0 = q := by
    change s.mem.read64 (reg s 20 + 72) = q
    rw [field]
    exact (c.read e fit).trans value
  have step1 := site17 e first (Framed.read e c.frame _ _ (Or.inl (by
    rw [field]; exact e.geometry.state fit (by decide))))
  have upc : u.pc = (buffers a).entry + BitVec.ofNat 64 72 := by
    change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have step2 := site18 e (s := u) ⟨upc,c.live,c.frame⟩
  have run : Runs a (sendTest (buffers a) a.input.layout) s (opb4000120 u) := by
    have h := step1.append step2
    change Runs a [⟨_,4,[(.read,reg s 20 + 72,8)]⟩,⟨_,4,[]⟩] s (opb4000120 u) at h
    rw [c.stream] at h
    exact h
  refine ⟨_,run,?_⟩
  unfold opb4000120
  simp only [read, beq_iff_eq]
  by_cases test : q = 0 <;> simp only [show 0#64 = (0 : Address) from rfl, if_true, if_false, test] at read ⊢ <;>
    refine ⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,
      c.sp,c.state,c.stream,c.conn⟩,read,?_⟩ <;>
    change u.pc + _ = _ <;> rw [upc,BitVec.add_assoc] <;> rfl

theorem receive_test (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 108)
    (value : BitVec.ofNat 64 (readLE m (a.input.layout.stream + 304) 8) = q) :
    ∃ t, Runs a (receiveTest (buffers a) a.input.layout) s t ∧ Control a m t ∧
      reg t 0 = q ∧ t.pc = (buffers a).entry + BitVec.ofNat 64 (if q = 0 then 148 else 116) := by
  have fit : a.input.layout.stream + 304 + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.stream + 352 ≤ (buffers a).extent := a.input.room.stream
    omega
  have field : reg s 20 + 304 = ptr (buffers a) (a.input.layout.stream + 304) := by
    rw [c.stream]
    exact ptr_add _ _ 304
  have first : At a s 108 := c.atPC pc
  let u := opf9409a80 s
  have read : reg u 0 = q := by
    change s.mem.read64 (reg s 20 + 304) = q
    rw [field]
    exact (c.read e fit).trans value
  have step1 := site27 e first (Framed.read e c.frame _ _ (Or.inl (by
    rw [field]; exact e.geometry.state fit (by decide))))
  have upc : u.pc = (buffers a).entry + BitVec.ofNat 64 112 := by
    change s.pc + 4 = _
    rw [pc,BitVec.add_assoc]
    rfl
  have step2 := site28 e (s := u) ⟨upc,c.live,c.frame⟩
  have run : Runs a (receiveTest (buffers a) a.input.layout) s (opb4000120 u) := by
    have h := step1.append step2
    change Runs a [⟨_,4,[(.read,reg s 20 + 304,8)]⟩,⟨_,4,[]⟩] s (opb4000120 u) at h
    rw [c.stream] at h
    exact h
  refine ⟨_,run,?_⟩
  unfold opb4000120
  simp only [read, beq_iff_eq]
  by_cases test : q = 0 <;> simp only [show 0#64 = (0 : Address) from rfl, if_true, if_false, test] at read ⊢ <;>
    refine ⟨⟨c.frame,c.view,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,
      c.sp,c.state,c.stream,c.conn⟩,read,?_⟩ <;>
    change u.pc + _ = _ <;> rw [upc,BitVec.add_assoc] <;> rfl

end Quic.StreamFree.ARM64
