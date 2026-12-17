import Proofs.QuicConnFreeX86Ready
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

theorem spaces (e : Loaded load a) (c : Ready a .spaces m s) :
    ∃ t, Runs a (spaceStart (buffers a)) s t ∧ Ready a (.tx 0) m t := by
  have h := c.control
  have p0 := h.atPC (off := 147) c.pc
  let u1 : Cpu := {s with regs := {s.regs with rbp := s.regs.rbx + 344}, rip := s.rip+7}
  have r0 := site38 e p0
  have p1 : At a u1 154 := by
    refine ⟨?_,h.live,h.frame⟩
    change s.rip + 7 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  let u2 : Cpu := {u1 with regs := {u1.regs with r12 := 3}, rip := u1.rip+6}
  have r1 := site39 e p1
  have p2 : At a u2 160 := by
    refine ⟨?_,h.live,h.frame⟩
    change u1.rip + 6 = _
    rw [p1.pc,BitVec.add_assoc]
    rfl
  have field : u2.regs.rbp = ptr (buffers a) (a.input.layout.space 0) := by
    change s.regs.rbx + 344 = _
    rw [h.conn]; exact ptr_add _ _ 344
  have ctl : Control a m u2 := ⟨h.frame,h.view,h.spill,h.live,h.ambient,h.sp,h.state,h.conn⟩
  refine ⟨u2,?_,ctl,p2.pc,field,rfl⟩
  have run := r0.append r1
  simp only [observe,p0.pc,p1.pc,List.cons_append,List.nil_append] at run
  exact run

theorem head (e : Loaded load a) (c : Ready a .head m s)
    (read : readLE m a.input.layout.base.root 8 = i) :
    ∃ t, Runs a (readHead (buffers a) a.input.layout) s t ∧ Ready a (.loop i) m t := by
  have h := c.control
  have fit : a.input.layout.conn + 2184 + 8 ≤ (buffers a).extent := by
    have bound : a.input.layout.conn + 2520 ≤ (buffers a).extent := a.input.room.connection
    omega
  have small : i < 2^64 := by rw [← read]; exact Quic.StreamDropRx.readLE_bound _ _ _
  change readLE m (a.input.layout.conn + 2184) 8 = i at read
  have p0 := h.atPC (off := 244) c.pc
  let u1 : Cpu := {s with regs := {s.regs with r12 := s.mem.readSize .q (s.regs.rbx+2184)}, rip := s.rip+7}
  have eq : s.regs.rbx + 2184 = ptr (buffers a) (a.input.layout.conn + 2184) := by
    rw [h.conn]; exact ptr_add _ _ 2184
  have loaded : u1.regs.r12 = BitVec.ofNat 64 i := by
    change s.mem.readSize .q (s.regs.rbx + 2184) = _
    rw [eq,h.read e fit,read]
  have r0 := site55 e p0
  have p1 : At a u1 251 := by
    refine ⟨?_,h.live,h.frame⟩
    change s.rip + 7 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  have ctl : Control a m u1 := ⟨h.frame,h.view,h.spill,h.live,h.ambient,h.sp,h.state,h.conn⟩
  refine ⟨u1,?_,ctl,p1.pc,loaded,small⟩
  simp [observe,Ea.addr,Ea.offset,Regs.get,Size.bytes] at r0; erw [p0.pc,h.conn] at r0
  exact r0

end Quic.ConnFree.X86_64
