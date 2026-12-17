import Proofs.QuicConnFreeX86Loops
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

theorem wipe_tx (e : Loaded load a) (c : Control a m s) (ok : i < 3) (b : Cursor a s i)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 210) :
    ∃ t, Runs a [⟨(buffers a).entry + 210, 11, [(.write, stateAt (buffers a) (a.input.layout.space i) + 368, 8)]⟩] s t ∧
      Control a ((zero ((a.input.layout.space i) + 368)).apply m) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 221 ∧ Cursor a t i := by
  have fit : (a.input.layout.space i) + 368 + 8 ≤ (buffers a).extent := by
    have bound : (a.input.layout.space i) + 496 ≤ (buffers a).extent := a.input.room.space i ok
    omega
  have p0 := c.atPC (off := 210) pc
  let u1 : Cpu := {s with mem := s.mem.writeSize .q (s.regs.rbp+368) 0, rip := s.rip+11}
  have loc : s.regs.rbp + 368 = ptr (buffers a) ((a.input.layout.space i) + 368) := by rw [b.1]; exact ptr_add _ _ 368
  have slot : inside (buffers a).stateRegion (s.regs.rbp + 368) 8 := by
    rw [loc]; exact e.geometry.state fit (by decide)
  have r0 := site50 e p0
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u1) (w := 0) (.inl slot) rfl
  rw [loc] at mem
  obtain ⟨view,spill⟩ := c.stored e (t := u1) fit (n := 0) (by decide) mem
  have p1 : At a u1 221 := by
    refine ⟨?_,c.live,f⟩
    change s.rip + 11 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  refine ⟨u1,?_,⟨f,view,spill,c.live,c.ambient,c.sp,c.state,c.conn⟩,p1.pc,b.1,b.2⟩
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at r0; erw [p0.pc,b.1] at r0
  exact r0

theorem wipe_rx (e : Loaded load a) (c : Control a m s) (ok : i < 3) (b : Cursor a s i)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 221) :
    ∃ t, Runs a [⟨(buffers a).entry + 221, 11, [(.write, stateAt (buffers a) (a.input.layout.space i) + 392, 8)]⟩] s t ∧
      Control a ((zero ((a.input.layout.space i) + 392)).apply m) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 232 ∧ Cursor a t i := by
  have fit : (a.input.layout.space i) + 392 + 8 ≤ (buffers a).extent := by
    have bound : (a.input.layout.space i) + 496 ≤ (buffers a).extent := a.input.room.space i ok
    omega
  have p0 := c.atPC (off := 221) pc
  let u1 : Cpu := {s with mem := s.mem.writeSize .q (s.regs.rbp+392) 0, rip := s.rip+11}
  have loc : s.regs.rbp + 392 = ptr (buffers a) ((a.input.layout.space i) + 392) := by rw [b.1]; exact ptr_add _ _ 392
  have slot : inside (buffers a).stateRegion (s.regs.rbp + 392) 8 := by
    rw [loc]; exact e.geometry.state fit (by decide)
  have r0 := site51 e p0
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u1) (w := 0) (.inl slot) rfl
  rw [loc] at mem
  obtain ⟨view,spill⟩ := c.stored e (t := u1) fit (n := 0) (by decide) mem
  have p1 : At a u1 232 := by
    refine ⟨?_,c.live,f⟩
    change s.rip + 11 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  refine ⟨u1,?_,⟨f,view,spill,c.live,c.ambient,c.sp,c.state,c.conn⟩,p1.pc,b.1,b.2⟩
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at r0; erw [p0.pc,b.1] at r0
  exact r0

theorem wipe_tls (e : Loaded load a) (c : Control a m s) (zeroReg : s.regs.rax = 0)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 314) :
    ∃ t, Runs a [⟨(buffers a).entry + 314, 7, [(.write, stateAt (buffers a) a.input.layout.conn + 2032, 8)]⟩] s t ∧
      Control a ((zero (a.input.layout.conn + 2032)).apply m) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 321 ∧ t.regs.rax = 0 := by
  have fit : a.input.layout.conn + 2032 + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.conn + 2520 ≤ (buffers a).extent := a.input.room.connection
    omega
  have p0 := c.atPC (off := 314) pc
  let u1 : Cpu := {s with mem := s.mem.writeSize .q (s.regs.rbx+2032) s.regs.rax, rip := s.rip+7}
  have loc : s.regs.rbx + 2032 = ptr (buffers a) (a.input.layout.conn + 2032) := by rw [c.conn]; exact ptr_add _ _ 2032
  have slot : inside (buffers a).stateRegion (s.regs.rbx + 2032) 8 := by
    rw [loc]; exact e.geometry.state fit (by decide)
  have r0 := site71 e p0
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u1) (w := s.regs.rax) (.inl slot) rfl
  rw [loc,zeroReg] at mem
  obtain ⟨view,spill⟩ := c.stored e (t := u1) fit (n := 0) (by decide) mem
  have p1 : At a u1 321 := by
    refine ⟨?_,c.live,f⟩
    change s.rip + 7 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  refine ⟨u1,?_,⟨f,view,spill,c.live,c.ambient,c.sp,c.state,c.conn⟩,p1.pc,zeroReg⟩
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at r0; erw [p0.pc,c.conn] at r0
  exact r0

theorem wipe_sent (e : Loaded load a) (c : Control a m s) (zeroReg : s.regs.rax = 0)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 321) :
    ∃ t, Runs a [⟨(buffers a).entry + 321, 7, [(.write, stateAt (buffers a) a.input.layout.conn + 2192, 8)]⟩] s t ∧
      Control a ((zero (a.input.layout.conn + 2192)).apply m) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 328 ∧ t.regs.rax = 0 := by
  have fit : a.input.layout.conn + 2192 + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.conn + 2520 ≤ (buffers a).extent := a.input.room.connection
    omega
  have p0 := c.atPC (off := 321) pc
  let u1 : Cpu := {s with mem := s.mem.writeSize .q (s.regs.rbx+2192) s.regs.rax, rip := s.rip+7}
  have loc : s.regs.rbx + 2192 = ptr (buffers a) (a.input.layout.conn + 2192) := by rw [c.conn]; exact ptr_add _ _ 2192
  have slot : inside (buffers a).stateRegion (s.regs.rbx + 2192) 8 := by
    rw [loc]; exact e.geometry.state fit (by decide)
  have r0 := site72 e p0
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u1) (w := s.regs.rax) (.inl slot) rfl
  rw [loc,zeroReg] at mem
  obtain ⟨view,spill⟩ := c.stored e (t := u1) fit (n := 0) (by decide) mem
  have p1 : At a u1 328 := by
    refine ⟨?_,c.live,f⟩
    change s.rip + 7 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  refine ⟨u1,?_,⟨f,view,spill,c.live,c.ambient,c.sp,c.state,c.conn⟩,p1.pc,zeroReg⟩
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at r0; erw [p0.pc,c.conn] at r0
  exact r0

theorem wipe_token (e : Loaded load a) (c : Control a m s) (zeroReg : s.regs.rax = 0)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 328) :
    ∃ t, Runs a [⟨(buffers a).entry + 328, 7, [(.write, stateAt (buffers a) a.input.layout.conn + 328, 8)]⟩] s t ∧
      Control a ((zero (a.input.layout.conn + 328)).apply m) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 335 ∧ t.regs.rax = 0 := by
  have fit : a.input.layout.conn + 328 + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.conn + 2520 ≤ (buffers a).extent := a.input.room.connection
    omega
  have p0 := c.atPC (off := 328) pc
  let u1 : Cpu := {s with mem := s.mem.writeSize .q (s.regs.rbx+328) s.regs.rax, rip := s.rip+7}
  have loc : s.regs.rbx + 328 = ptr (buffers a) (a.input.layout.conn + 328) := by rw [c.conn]; exact ptr_add _ _ 328
  have slot : inside (buffers a).stateRegion (s.regs.rbx + 328) 8 := by
    rw [loc]; exact e.geometry.state fit (by decide)
  have r0 := site73 e p0
  obtain ⟨f,mem⟩ := store_at e c.frame (t := u1) (w := s.regs.rax) (.inl slot) rfl
  rw [loc,zeroReg] at mem
  obtain ⟨view,spill⟩ := c.stored e (t := u1) fit (n := 0) (by decide) mem
  have p1 : At a u1 335 := by
    refine ⟨?_,c.live,f⟩
    change s.rip + 7 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  refine ⟨u1,?_,⟨f,view,spill,c.live,c.ambient,c.sp,c.state,c.conn⟩,p1.pc,zeroReg⟩
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at r0; erw [p0.pc,c.conn] at r0
  exact r0

end Quic.ConnFree.X86_64
