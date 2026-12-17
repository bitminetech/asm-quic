import Proofs.QuicConnFreeARM64Ready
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

theorem spaces (e : Loaded load a) (c : Ready a .spaces m s) :
    ∃ t, Runs a (spaceStart (buffers a)) s t ∧ Ready a (.tx 0) m t := by
  have h := c.control
  have p0 := h.atPC (off := 144) c.pc
  let u1 := op91056274 s
  have r0 := site36 e p0
  have p1 : At a u1 148 := by
    refine ⟨?_,h.live,h.frame⟩
    change s.pc + 4 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  let u2 := opd2800075 u1
  have r1 := site37 e p1
  have p2 : At a u2 152 := by
    refine ⟨?_,h.live,h.frame⟩
    change u1.pc + 4 = _
    rw [p1.pc,BitVec.add_assoc]
    rfl
  have field : reg u2 20 = ptr (buffers a) (a.input.layout.space 0) := by
    change reg s 19 + 344 = _
    rw [h.conn]; exact ptr_add _ _ 344
  have ctl : Control a m u2 := ⟨h.frame,h.view,h.spill,h.live,h.vector,h.thread,h.fpsr,h.reserved,h.sp,h.state,h.conn⟩
  refine ⟨u2,?_,ctl,p2.pc,field,rfl⟩
  have run := r0.append r1
  simp only [observe,List.cons_append,List.nil_append] at run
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
  have p0 := h.atPC (off := 212) c.pc
  let u1 := opf9444674 s
  have eq : reg s 19 + 2184 = ptr (buffers a) (a.input.layout.conn + 2184) := by
    rw [h.conn]; exact ptr_add _ _ 2184
  have loaded : reg u1 20 = BitVec.ofNat 64 i := by
    change s.mem.read64 (reg s 19 + 2184) = _
    rw [eq,h.read e fit,read]
  have r0 := site53 e p0 (by rw [eq]; exact h.frame.read e _ _ (.inl (e.geometry.state fit (by decide))))
  have p1 : At a u1 216 := by
    refine ⟨?_,h.live,h.frame⟩
    change s.pc + 4 = _
    rw [p0.pc,BitVec.add_assoc]
    rfl
  have ctl : Control a m u1 := ⟨h.frame,h.view,h.spill,h.live,h.vector,h.thread,h.fpsr,h.reserved,h.sp,h.state,h.conn⟩
  refine ⟨u1,?_,ctl,p1.pc,loaded,small⟩
  simp only [observe,h.conn] at r0
  exact r0

end Quic.ConnFree.ARM64
