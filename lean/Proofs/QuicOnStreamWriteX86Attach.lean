import Proofs.QuicOnStreamWriteX86Tail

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

def linkedArena (a : Invocation os) := placed a.b (original a) a.x.linked
def queuedArena (a : Invocation os) := placed a.b (original a) a.x.queued

def attachLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 231, 4, [(.write,streamPtr p x + 72,8)]⟩,
   ⟨p.entry + 235, 4, [(.read,streamPtr p x + 96,8)]⟩,
   ⟨p.entry + 239, 4, [(.write,streamPtr p x + 88,8)]⟩]

theorem attach_scope (e : Loaded load a) (q : QueueFields a.b a.x) :
    Scoped os.profile a.b (attachLog a.b a.x) := by
  have size : (a.b.code os.profile).size = 290 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 231) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl q.head.hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 235) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inl q.total.hit)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 239) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl q.base.hit))) ?_
  exact Scoped.empty

theorem attach (e : Loaded load a) (q : QueueFields a.b a.x)
    (c : Control a (copyArena a) s) (live : Active a s) (off : s.regs.r12 = BitVec.ofNat 64 a.x.chunk)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 231) (empty : a.x.tail = 0) :
    ∃ t, Runs a (attachLog a.b a.x) s t ∧ Control a (linkedArena a) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 243 ∧ Active a t ∧ t.regs.r12 = BitVec.ofNat 64 a.x.chunk := by
  have p56 := c.atPC (off := 231) pc
  have dst : s.regs.rbp + 72 = streamPtr a.b a.x + 72 :=
    congrArg (· + 72) live.ptr
  let u57 := op4c896548 s
  have r56 := site56 e p56
  obtain ⟨first,m1⟩ := store_at e c.frame (t := u57) (w := BitVec.ofNat 64 a.x.chunk)
    (.inl q.head.hit) (by rw [← dst,← off];rfl)
  have p57 : At a u57 235 := by
    refine ⟨?_,c.live,first⟩
    change s.rip + 4 = _
    rw [p56.pc,BitVec.add_assoc]
    rfl
  have src : u57.regs.rbp + 96 = streamPtr a.b a.x + 96 :=
    congrArg (· + 96) live.ptr
  obtain ⟨firstView,same⟩ := q.head.store e.geometry (orig := original a)
    (r := a.x.copied) c.view q.small m1
  have read := q.total.read e.geometry (orig := original a) (r := withHead a.x) firstView
  rw [q.headTotal] at read
  have old : u57.mem.readSize .q (u57.regs.rbp + 96) =
      BitVec.ofNat 64 a.x.written := by
    rw [src,read_word _ _ (q.total.fit e.geometry)];exact read
  let u58 := op488b4560 u57
  have r57 := site57 e p57
  have p58 : At a u58 239 := by
    refine ⟨?_,c.live,first⟩
    change u57.rip + 4 = _
    rw [p57.pc,BitVec.add_assoc]
    rfl
  have dest : u58.regs.rbp + 88 = streamPtr a.b a.x + 88 :=
    congrArg (· + 88) live.ptr
  have value : u58.regs.rax = BitVec.ofNat 64 (a.x.written) := old
  let u59 := op48894558 u58
  have r58 := site58 e p58
  obtain ⟨frame,m2⟩ := store_at e first (t := u59) (w := BitVec.ofNat 64 (a.x.written))
    (.inl q.base.hit) (by rw [← dest,← value];rfl)
  have p59 : At a u59 243 := by
    refine ⟨?_,c.live,frame⟩
    change u58.rip + 4 = _
    rw [p58.pc,BitVec.add_assoc]
    rfl
  obtain ⟨view,after⟩ := q.base.store e.geometry firstView
    (w := a.x.written) (by have := q.written;omega) m2
  obtain ⟨spill,event⟩ := carry_stack e _ c (t := u59) (same.trans after)
  have linked : View a.b (bytes u59.mem) (linkedArena a) := by
    rw [linkedArena,Input.linked,if_pos empty]; exact view
  refine ⟨u59,?_,⟨frame,linked,spill,c.live,c.ambient,c.reserved,c.sp,c.state,event⟩,
    p59.pc,⟨live.ptr,live.count⟩,off⟩
  have run := ((r56.append r57).append r58)
  simp only [observe,List.cons_append,List.nil_append,p56.pc,p57.pc,p58.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,dst,src,dest,show s.regs.rbp + 0 = s.regs.rbp by bv_omega,show u57.regs.rbp + 0 = u57.regs.rbp by bv_omega,show u58.regs.rbp + 0 = u58.regs.rbp by bv_omega] at run
  exact run

end Quic.OnStreamWrite.X86_64
