import Proofs.QuicConnFreeARM64Loops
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

theorem wipe_tx (e : Loaded load a) (c : Control a m s) (ok : i < 3) (b : Cursor a s i)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 192) :
    ∃ t, Runs a [⟨(buffers a).entry + 192, 4, [(.write, stateAt (buffers a) (a.input.layout.space i) + 368, 8)]⟩] s t ∧
      Control a ((zero ((a.input.layout.space i) + 368)).apply m) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 196 ∧ Cursor a t i := by
  have fit : (a.input.layout.space i) + 368 + 8 ≤ (buffers a).extent := by
    have bound : (a.input.layout.space i) + 496 ≤ (buffers a).extent := a.input.room.space i ok
    omega
  have p0 := c.atPC (off := 192) pc
  let u1 := opf900ba9f s
  have loc : reg s 20 + 368 = ptr (buffers a) ((a.input.layout.space i) + 368) := by rw [b.1]; exact ptr_add _ _ 368
  have slot : inside (buffers a).stateRegion (reg s 20 + 368) 8 := by
    rw [loc]; exact e.geometry.state fit (by decide)
  have r0 := site48 e p0 (c.frame.write e _ _ (.inl slot))
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u1) (w := 0) (.inl slot) rfl
  rw [loc] at mem
  obtain ⟨view,spill⟩ := c.stored e (t := u1) fit (n := 0) (by decide) mem
  have p1 : At a u1 196 := by
    refine ⟨?_,c.live,f⟩
    change s.pc + 4 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  refine ⟨u1,?_,⟨f,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.conn⟩,p1.pc,b.1,b.2⟩
  simp only [observe,b.1] at r0
  exact r0

theorem wipe_rx (e : Loaded load a) (c : Control a m s) (ok : i < 3) (b : Cursor a s i)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 196) :
    ∃ t, Runs a [⟨(buffers a).entry + 196, 4, [(.write, stateAt (buffers a) (a.input.layout.space i) + 392, 8)]⟩] s t ∧
      Control a ((zero ((a.input.layout.space i) + 392)).apply m) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 200 ∧ Cursor a t i := by
  have fit : (a.input.layout.space i) + 392 + 8 ≤ (buffers a).extent := by
    have bound : (a.input.layout.space i) + 496 ≤ (buffers a).extent := a.input.room.space i ok
    omega
  have p0 := c.atPC (off := 196) pc
  let u1 := opf900c69f s
  have loc : reg s 20 + 392 = ptr (buffers a) ((a.input.layout.space i) + 392) := by rw [b.1]; exact ptr_add _ _ 392
  have slot : inside (buffers a).stateRegion (reg s 20 + 392) 8 := by
    rw [loc]; exact e.geometry.state fit (by decide)
  have r0 := site49 e p0 (c.frame.write e _ _ (.inl slot))
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u1) (w := 0) (.inl slot) rfl
  rw [loc] at mem
  obtain ⟨view,spill⟩ := c.stored e (t := u1) fit (n := 0) (by decide) mem
  have p1 : At a u1 200 := by
    refine ⟨?_,c.live,f⟩
    change s.pc + 4 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  refine ⟨u1,?_,⟨f,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.conn⟩,p1.pc,b.1,b.2⟩
  simp only [observe,b.1] at r0
  exact r0

theorem wipe_tls (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 272) :
    ∃ t, Runs a [⟨(buffers a).entry + 272, 4, [(.write, stateAt (buffers a) a.input.layout.conn + 2032, 8)]⟩] s t ∧
      Control a ((zero (a.input.layout.conn + 2032)).apply m) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 276 := by
  have fit : a.input.layout.conn + 2032 + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.conn + 2520 ≤ (buffers a).extent := a.input.room.connection
    omega
  have p0 := c.atPC (off := 272) pc
  let u1 := opf903fa7f s
  have loc : reg s 19 + 2032 = ptr (buffers a) (a.input.layout.conn + 2032) := by rw [c.conn]; exact ptr_add _ _ 2032
  have slot : inside (buffers a).stateRegion (reg s 19 + 2032) 8 := by
    rw [loc]; exact e.geometry.state fit (by decide)
  have r0 := site68 e p0 (c.frame.write e _ _ (.inl slot))
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u1) (w := 0) (.inl slot) rfl
  rw [loc] at mem
  obtain ⟨view,spill⟩ := c.stored e (t := u1) fit (n := 0) (by decide) mem
  have p1 : At a u1 276 := by
    refine ⟨?_,c.live,f⟩
    change s.pc + 4 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  refine ⟨u1,?_,⟨f,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.conn⟩,p1.pc⟩
  simp only [observe,c.conn] at r0
  exact r0

theorem wipe_sent (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 276) :
    ∃ t, Runs a [⟨(buffers a).entry + 276, 4, [(.write, stateAt (buffers a) a.input.layout.conn + 2192, 8)]⟩] s t ∧
      Control a ((zero (a.input.layout.conn + 2192)).apply m) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 280 := by
  have fit : a.input.layout.conn + 2192 + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.conn + 2520 ≤ (buffers a).extent := a.input.room.connection
    omega
  have p0 := c.atPC (off := 276) pc
  let u1 := opf9044a7f s
  have loc : reg s 19 + 2192 = ptr (buffers a) (a.input.layout.conn + 2192) := by rw [c.conn]; exact ptr_add _ _ 2192
  have slot : inside (buffers a).stateRegion (reg s 19 + 2192) 8 := by
    rw [loc]; exact e.geometry.state fit (by decide)
  have r0 := site69 e p0 (c.frame.write e _ _ (.inl slot))
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u1) (w := 0) (.inl slot) rfl
  rw [loc] at mem
  obtain ⟨view,spill⟩ := c.stored e (t := u1) fit (n := 0) (by decide) mem
  have p1 : At a u1 280 := by
    refine ⟨?_,c.live,f⟩
    change s.pc + 4 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  refine ⟨u1,?_,⟨f,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.conn⟩,p1.pc⟩
  simp only [observe,c.conn] at r0
  exact r0

theorem wipe_token (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 280) :
    ∃ t, Runs a [⟨(buffers a).entry + 280, 4, [(.write, stateAt (buffers a) a.input.layout.conn + 328, 8)]⟩] s t ∧
      Control a ((zero (a.input.layout.conn + 328)).apply m) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 284 := by
  have fit : a.input.layout.conn + 328 + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.conn + 2520 ≤ (buffers a).extent := a.input.room.connection
    omega
  have p0 := c.atPC (off := 280) pc
  let u1 := opf900a67f s
  have loc : reg s 19 + 328 = ptr (buffers a) (a.input.layout.conn + 328) := by rw [c.conn]; exact ptr_add _ _ 328
  have slot : inside (buffers a).stateRegion (reg s 19 + 328) 8 := by
    rw [loc]; exact e.geometry.state fit (by decide)
  have r0 := site70 e p0 (c.frame.write e _ _ (.inl slot))
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u1) (w := 0) (.inl slot) rfl
  rw [loc] at mem
  obtain ⟨view,spill⟩ := c.stored e (t := u1) fit (n := 0) (by decide) mem
  have p1 : At a u1 284 := by
    refine ⟨?_,c.live,f⟩
    change s.pc + 4 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  refine ⟨u1,?_,⟨f,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.conn⟩,p1.pc⟩
  simp only [observe,c.conn] at r0
  exact r0

end Quic.ConnFree.ARM64
