import Proofs.QuicStreamFreeX86Read
import Proofs.QuicStreamFreeX86Fetch
import Proofs.QuicStreamFreeX86Bound
import Proofs.QuicStreamAdvanceX86Memory
import Proofs.QuicStreamFreeFence

namespace Quic.StreamFree.X86_64

open X86
open Quic.Baseline Quic.StreamFree.Registered
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {m : Bytes} {i j : Nat} {v : Address}

theorem replace_head (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 191) (d : Directory a.input.layout m a.input.heap.start) :
    ∃ t, Runs a (replaceHead (buffers a) a.input.layout) s t ∧
      Control a ((Write.mk a.input.layout.root 8 (front a.input.layout.later)).apply m) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 272 := by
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
  have source : s.regs.rbp+24 = ptr (buffers a) (a.input.layout.stream + 24) := by
    rw [c.stream]
    exact ptr_add _ _ 24
  have p49 : At a s 191 := c.atPC pc
  let u50 : Cpu := {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rbp+24)}, rip := s.rip+4}
  have r49 := site49 e p49
  have p50 : At a u50 195 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 4 = _
    rw [p49.pc,BitVec.add_assoc]
    rfl
  let u51 : Cpu := {u50 with mem := u50.mem.writeSize .q (u50.regs.r12+2184) u50.regs.rcx, rip := u50.rip+8}
  have base : u50.regs.r12 = ptr (buffers a) a.input.layout.conn := c.conn
  have field : u50.regs.r12 + 2184 = ptr (buffers a) a.input.layout.root := by
    rw [base]
    exact ptr_add _ _ 2184
  have allow : inside (buffers a).stateRegion (u50.regs.r12 + 2184) 8 := by
    rw [field]
    exact e.geometry.state fit (by decide)
  have r50 := site50 e p50
  have got : u50.regs.rcx = BitVec.ofNat 64 (front a.input.layout.later) := by
    change s.mem.readSize .q (s.regs.rbp+24) = _
    rw [source,c.read e src,next]
  obtain ⟨f,mem⟩ := store_at e p50.frame (t := u51) (w := u50.regs.rcx) (.inl allow) rfl
  rw [field,got] at mem
  obtain ⟨view,spill⟩ := c.stored e (t := u51) fit small mem
  have loc : u51.rip = (buffers a).entry + BitVec.ofNat 64 203 := by
    change u50.rip + 8 = _
    rw [p50.pc,BitVec.add_assoc]
    rfl
  have p51 : At a u51 203 := ⟨loc,c.live,f⟩
  let u52 : Cpu := {u51 with rip := u51.rip+2+(67)}
  have finish : u51.rip+2+67 = (buffers a).entry + BitVec.ofNat 64 272 := by
    rw [loc,BitVec.add_assoc,BitVec.add_assoc]
    rfl
  have r51 := site51 e p51 (by rw [finish]; exact code_canonical e _ (by decide))
  refine ⟨u52,?_,⟨f,view,spill,c.live,c.ambient,c.sp,c.state,c.stream,c.conn⟩,finish⟩
  have path := ((r49.append r50).append r51)
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,c.stream,base,p49.pc,p50.pc,p51.pc] at path
  exact path

theorem replace_next (e : Loaded load a) (c : Control a m s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 264) (d : Directory a.input.layout m a.input.heap.start)
    (valid : i < a.input.layout.streams) (slot : s.regs.rax = (ptr (buffers a) (a.input.layout.slot i))) :
    ∃ t, Runs a (replaceNext (buffers a) a.input.layout i) s t ∧
      Control a ((Write.mk (a.input.layout.next i) 8 (front a.input.layout.later)).apply m) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 272 := by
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
  have source : s.regs.rbp+24 = ptr (buffers a) (a.input.layout.stream + 24) := by
    rw [c.stream]
    exact ptr_add _ _ 24
  have p67 : At a s 264 := c.atPC pc
  let u68 : Cpu := {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rbp+24)}, rip := s.rip+4}
  have r67 := site67 e p67
  have p68 : At a u68 268 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 4 = _
    rw [p67.pc,BitVec.add_assoc]
    rfl
  let u69 : Cpu := {u68 with mem := u68.mem.writeSize .q (u68.regs.rax+24) u68.regs.rcx, rip := u68.rip+4}
  have base : u68.regs.rax = ptr (buffers a) (a.input.layout.slot i) := slot
  have field : u68.regs.rax + 24 = ptr (buffers a) (a.input.layout.next i) := by
    rw [base]
    exact ptr_add _ _ 24
  have allow : inside (buffers a).stateRegion (u68.regs.rax + 24) 8 := by
    rw [field]
    exact e.geometry.state fit (by decide)
  have r68 := site68 e p68
  have got : u68.regs.rcx = BitVec.ofNat 64 (front a.input.layout.later) := by
    change s.mem.readSize .q (s.regs.rbp+24) = _
    rw [source,c.read e src,next]
  obtain ⟨f,mem⟩ := store_at e p68.frame (t := u69) (w := u68.regs.rcx) (.inl allow) rfl
  rw [field,got] at mem
  obtain ⟨view,spill⟩ := c.stored e (t := u69) fit small mem
  have loc : u69.rip = (buffers a).entry + BitVec.ofNat 64 272 := by
    change u68.rip + 4 = _
    rw [p68.pc,BitVec.add_assoc]
    rfl
  refine ⟨u69,?_,⟨f,view,spill,c.live,c.ambient,c.sp,c.state,c.stream,c.conn⟩,loc⟩
  have path := (r67.append r68)
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes,c.stream,base,p67.pc,p68.pc] at path
  exact path

end Quic.StreamFree.X86_64
