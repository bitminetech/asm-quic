import Proofs.QuicOnStreamWriteX86Attempt
import Proofs.QuicOnStreamWriteArena

namespace Quic.OnStreamWrite.X86_64

open X86
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem carry_stack (e : Loaded load a) (m : Bytes) (c : Control a m s)
    (h : StackSame os.profile a.b (bytes s.mem) (bytes t.mem)) :
    Spill (saveBase a.b) (saved a) (bytes t.mem) ∧ wordAt (bytes t.mem) (frameBase a.b) = a.b.event := by
  constructor
  · intro j hj
    exact (h _ (save_cell e j hj).read).trans (c.spill j hj)
  · have cell := (temp_position e (d := 0) (by decide) (by decide)).1.read
    rw [localAt,show frameBase a.b + BitVec.ofNat 64 0 = frameBase a.b by bv_omega] at cell
    exact (h _ cell).trans c.event

def initLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 169, 3, []⟩,
   ⟨p.entry + 172, 5, []⟩,
   ⟨p.entry + 177, 7, [(.write,chunkPtr p x,8)]⟩,
   ⟨p.entry + 184, 4, [(.write,chunkPtr p x + 8,8)]⟩]

theorem init_scope (e : Loaded load a) (room : Space a.x) :
    Scoped os.profile a.b (initLog a.b a.x) := by
  obtain ⟨head,len⟩ := e.input.chunkFields e.geometry room
  have size : (a.b.code os.profile).size = 290 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 169) (w := 3) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 172) (w := 5) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 177) (w := 7) (by rw [size];decide) (by decide) (singleAccess (.inl head.hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 184) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl len.hit))) ?_
  exact Scoped.empty

def initArena (a : Invocation os) := placed a.b (original a) a.x.initialized

theorem init_chunk (e : Loaded load a) (c : Control a (allocatedArena a) s)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 169) (live : Active a s)
    (value : s.regs.rax = BitVec.ofNat 64 a.x.chunk) (room : Space a.x) :
    ∃ t, Runs a (initLog a.b a.x) s t ∧ Control a (initArena a) t ∧ Active a t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 188 ∧ t.regs.r12 = BitVec.ofNat 64 a.x.chunk ∧
      t.regs.rax = chunkPtr a.b a.x := by
  obtain ⟨head,len⟩ := e.input.chunkFields e.geometry room
  have p41 := c.atPC (off := 169) pc
  let u42 := op4989c4 s
  have r41 := site41 e p41
  have p42 : At a u42 172 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.rip + 3 = _
    rw [p41.pc,BitVec.add_assoc]
    rfl
  let u43 := op4b8d442500 u42
  have r42 := site42 e p42
  have p43 : At a u43 177 := by
    refine ⟨?_,c.live,c.frame⟩
    change u42.rip + 5 = _
    rw [p42.pc,BitVec.add_assoc]
    rfl
  have addr : u43.regs.rax = chunkPtr a.b a.x := by
    change s.regs.r13 + s.regs.rax = _
    rw [c.state,value]; rfl
  have start : u43.regs.rax + 0 = chunkPtr a.b a.x := by rw [addr]; bv_omega
  let u44 := op48c70000000000 u43
  have r43 := site43 e p43
  obtain ⟨first,m43⟩ := store_at e c.frame (t := u44) (w := 0)
    (.inl head.hit) (by rw [← start];rfl)
  have p44 : At a u44 184 := by
    refine ⟨?_,c.live,first⟩
    change u43.rip + 7 = _
    rw [p43.pc,BitVec.add_assoc]
    rfl
  have next : u44.regs.rax + 8 = chunkPtr a.b a.x + 8 := congrArg (· + 8) addr
  have val : u44.regs.rbx = BitVec.ofNat 64 a.x.count := live.count
  let u45 := op48895808 u44
  have r44 := site44 e p44
  obtain ⟨frame,m44⟩ := store_at e first (t := u45) (w := BitVec.ofNat 64 a.x.count)
    (.inl len.hit) (by rw [← next,← val];rfl)
  have p45 : At a u45 188 := by
    refine ⟨?_,c.live,frame⟩
    change u44.rip + 4 = _
    rw [p44.pc,BitVec.add_assoc]
    rfl
  obtain ⟨view1,same1⟩ := head.store e.geometry (orig := original a)
    (r := a.x.allocation.after a.x.arena) c.view (w := 0) (by decide) m43
  obtain ⟨view,same2⟩ := len.store e.geometry view1 e.input.smallCount m44
  obtain ⟨spill,event⟩ := carry_stack e _ c (t := u45) (same1.trans same2)
  refine ⟨u45,?_,⟨frame,view,spill,c.live,c.ambient,c.reserved,c.sp,c.state,event⟩,⟨live.ptr,live.count⟩,
    p45.pc,value,addr⟩
  have run := (((r41.append r42).append r43).append r44)
  simp only [observe,List.cons_append,List.nil_append,p41.pc,p42.pc,p43.pc,p44.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,addr,next,show u44.regs.rax + 0 = u44.regs.rax by bv_omega,show chunkPtr a.b a.x + 0 = chunkPtr a.b a.x by bv_omega] at run
  exact run

end Quic.OnStreamWrite.X86_64
