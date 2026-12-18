import Proofs.QuicOnStreamWriteARM64Attempt
import Proofs.QuicOnStreamWriteArena

namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem carry_stack (e : Loaded load a) (m : Bytes) (c : Control a m s)
    (h : StackSame os.profile a.b (bytes s.mem) (bytes t.mem)) :
    Spill (saveBase a.b) (saved a) (bytes t.mem) := by
  intro j hj
  exact (h _ (save_cell e j hj).read).trans (c.spill j hj)

def initLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 156, 4, []⟩,
   ⟨p.entry + 160, 4, []⟩,
   ⟨p.entry + 164, 4, [(.write,chunkPtr p x,8)]⟩,
   ⟨p.entry + 168, 4, [(.write,chunkPtr p x + 8,8)]⟩]

theorem init_scope (e : Loaded load a) (room : Space a.x) :
    Scoped os.profile a.b (initLog a.b a.x) := by
  obtain ⟨head,len⟩ := e.input.chunkFields e.geometry room
  have size : (a.b.code os.profile).size = 288 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 156) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 160) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 164) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl head.hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 168) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl len.hit))) ?_
  exact Scoped.empty

def initArena (a : Invocation os) := placed a.b (original a) a.x.initialized

theorem init_chunk (e : Loaded load a) (c : Control a (allocatedArena a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 156) (live : Active a s)
    (value : reg s 0 = BitVec.ofNat 64 a.x.chunk) (room : Space a.x) :
    ∃ t, Runs a (initLog a.b a.x) s t ∧ Control a (initArena a) t ∧ Active a t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 172 ∧ reg t 21 = BitVec.ofNat 64 a.x.chunk ∧
      reg t 22 = chunkPtr a.b a.x := by
  obtain ⟨head,len⟩ := e.input.chunkFields e.geometry room
  have p39 := c.atPC (off := 156) pc
  let u40 := opaa0003f5 s
  have r39 := site39 e p39
  have p40 : At a u40 160 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p39.pc,BitVec.add_assoc]
    rfl
  let u41 := op8b150276 u40
  have r40 := site40 e p40
  have p41 : At a u41 164 := by
    refine ⟨?_,c.live,c.frame⟩
    change u40.pc + 4 = _
    rw [p40.pc,BitVec.add_assoc]
    rfl
  have addr : reg u41 22 = chunkPtr a.b a.x := by
    change reg s 19 + reg s 0 = _
    rw [c.state,value]; rfl
  have start : reg u41 22 + 0 = chunkPtr a.b a.x := by rw [addr]; bv_omega
  let u42 := opf90002df u41
  have r41 := site41 e p41 (by rw [start]; exact c.frame.write e _ _ (.inl head.hit))
  obtain ⟨first,m41⟩ := store_at e c.frame (t := u42) (w := 0)
    (.inl head.hit) (by rw [← start];rfl)
  have p42 : At a u42 168 := by
    refine ⟨?_,c.live,first⟩
    change u41.pc + 4 = _
    rw [p41.pc,BitVec.add_assoc]
    rfl
  have next : reg u42 22 + 8 = chunkPtr a.b a.x + 8 := congrArg (· + 8) addr
  have val : reg u42 24 = BitVec.ofNat 64 a.x.count := live.count
  let u43 := opf90006d8 u42
  have r42 := site42 e p42 (by rw [next]; exact first.write e _ _ (.inl len.hit))
  obtain ⟨frame,m42⟩ := store_at e first (t := u43) (w := BitVec.ofNat 64 a.x.count)
    (.inl len.hit) (by rw [← next,← val];rfl)
  have p43 : At a u43 172 := by
    refine ⟨?_,c.live,frame⟩
    change u42.pc + 4 = _
    rw [p42.pc,BitVec.add_assoc]
    rfl
  obtain ⟨view1,same1⟩ := head.store e.geometry (orig := original a)
    (r := a.x.allocation.after a.x.arena) c.view (w := 0) (by decide) m41
  obtain ⟨view,same2⟩ := len.store e.geometry view1 e.input.smallCount m42
  have spill := carry_stack e _ c (t := u43) (same1.trans same2)
  refine ⟨u43,?_,⟨frame,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.event⟩,⟨live.ptr,live.count⟩,
    p43.pc,value,addr⟩
  have run := (((r39.append r40).append r41).append r42)
  simp only [observe,List.cons_append,List.nil_append,addr,next] at run
  exact run

end Quic.OnStreamWrite.ARM64
