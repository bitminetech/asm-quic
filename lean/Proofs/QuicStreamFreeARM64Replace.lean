import Proofs.QuicStreamFreeARM64Read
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

variable {m : Bytes} {i j : Nat} {v : Address}

theorem replace_head (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 188) (d : Directory a.input.layout m a.input.heap.start) :
    ∃ t, Runs a (replaceHead (buffers a) a.input.layout) s t ∧
      Control a ((Write.mk a.input.layout.root 8 (front a.input.layout.later)).apply m) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 260 := by
  have fit : a.input.layout.root + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.conn + 2520 ≤ (buffers a).extent := a.input.room.connection
    unfold Layout.root; omega
  have src : a.input.layout.stream + 24 + 8 ≤ (buffers a).extent := by
    have size : a.input.layout.stream + 352 ≤ (buffers a).extent := a.input.room.stream
    omega
  have next : readLE m (a.input.layout.stream + 24) 8 = front a.input.layout.later :=
    (Links.locate d.links).2.2.2.2.front_eq
  have small : front a.input.layout.later < 2^64 := by
    rw [← next]; exact Quic.StreamDropRx.readLE_bound _ _ _
  have source : reg s 20+24 = ptr (buffers a) (a.input.layout.stream + 24) := by
    rw [c.stream]
    exact ptr_add _ _ 24
  have p47 : At a s 188 := c.atPC pc
  let u48 := opf9400e8a s
  have r47 := site47 e p47 (by
    rw [source]
    exact c.frame.read e _ _ (.inl (e.geometry.state src (by decide))))
  have p48 : At a u48 192 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p47.pc,BitVec.add_assoc]
    rfl
  let u49 := opf90446aa u48
  have base : reg u48 21 = ptr (buffers a) a.input.layout.conn := c.conn
  have field : reg u48 21 + 2184 = ptr (buffers a) a.input.layout.root := by
    rw [base]
    exact ptr_add _ _ 2184
  have allow : inside (buffers a).stateRegion (reg u48 21 + 2184) 8 := by
    rw [field]
    exact e.geometry.state fit (by decide)
  have r48 := site48 e p48 (p48.frame.write e _ _ (.inl allow))
  have got : reg u48 10 = BitVec.ofNat 64 (front a.input.layout.later) := by
    change s.mem.read64 (reg s 20+24) = _
    rw [source,c.read e src,next]
  obtain ⟨f,mem⟩ := store_at e p48.frame (t := u49) (w := reg u48 10) (.inl allow) rfl
  rw [field,got] at mem
  obtain ⟨view,spill⟩ := c.stored e (t := u49) fit small mem
  have loc : u49.pc = (buffers a).entry + BitVec.ofNat 64 196 := by
    change u48.pc + 4 = _
    rw [p48.pc,BitVec.add_assoc]
    rfl
  have p49 : At a u49 196 := ⟨loc,c.live,f⟩
  let u50 := op14000010 u49
  have finish : u49.pc+64 = (buffers a).entry + BitVec.ofNat 64 260 := by
    rw [loc,BitVec.add_assoc]
    rfl
  have r49 := site49 e p49
  refine ⟨u50,?_,⟨f,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.stream,c.conn⟩,finish⟩
  have path := ((r47.append r48).append r49)
  simp only [observe,c.stream,base,List.cons_append,List.nil_append] at path
  exact path

theorem replace_next (e : Loaded load a) (c : Control a m s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 252) (d : Directory a.input.layout m a.input.heap.start)
    (valid : i < a.input.layout.streams) (slot : reg s 0 = (ptr (buffers a) (a.input.layout.slot i))) :
    ∃ t, Runs a (replaceNext (buffers a) a.input.layout i) s t ∧
      Control a ((Write.mk (a.input.layout.next i) 8 (front a.input.layout.later)).apply m) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 260 := by
  have fit : a.input.layout.next i + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.slot i + 352 ≤ (buffers a).extent := a.input.room.slot i valid
    unfold Layout.next; omega
  have src : a.input.layout.stream + 24 + 8 ≤ (buffers a).extent := by
    have size : a.input.layout.stream + 352 ≤ (buffers a).extent := a.input.room.stream
    omega
  have next : readLE m (a.input.layout.stream + 24) 8 = front a.input.layout.later :=
    (Links.locate d.links).2.2.2.2.front_eq
  have small : front a.input.layout.later < 2^64 := by
    rw [← next]; exact Quic.StreamDropRx.readLE_bound _ _ _
  have source : reg s 20+24 = ptr (buffers a) (a.input.layout.stream + 24) := by
    rw [c.stream]
    exact ptr_add _ _ 24
  have p63 : At a s 252 := c.atPC pc
  let u64 := opf9400e8a s
  have r63 := site63 e p63 (by
    rw [source]
    exact c.frame.read e _ _ (.inl (e.geometry.state src (by decide))))
  have p64 : At a u64 256 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p63.pc,BitVec.add_assoc]
    rfl
  let u65 := opf9000c0a u64
  have base : reg u64 0 = ptr (buffers a) (a.input.layout.slot i) := slot
  have field : reg u64 0 + 24 = ptr (buffers a) (a.input.layout.next i) := by
    rw [base]
    exact ptr_add _ _ 24
  have allow : inside (buffers a).stateRegion (reg u64 0 + 24) 8 := by
    rw [field]
    exact e.geometry.state fit (by decide)
  have r64 := site64 e p64 (p64.frame.write e _ _ (.inl allow))
  have got : reg u64 10 = BitVec.ofNat 64 (front a.input.layout.later) := by
    change s.mem.read64 (reg s 20+24) = _
    rw [source,c.read e src,next]
  obtain ⟨f,mem⟩ := store_at e p64.frame (t := u65) (w := reg u64 10) (.inl allow) rfl
  rw [field,got] at mem
  obtain ⟨view,spill⟩ := c.stored e (t := u65) fit small mem
  have loc : u65.pc = (buffers a).entry + BitVec.ofNat 64 260 := by
    change u64.pc + 4 = _
    rw [p64.pc,BitVec.add_assoc]
    rfl
  refine ⟨u65,?_,⟨f,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.stream,c.conn⟩,loc⟩
  have path := (r63.append r64)
  simp only [observe,c.stream,base,List.cons_append,List.nil_append] at path
  exact path

end Quic.StreamFree.ARM64
