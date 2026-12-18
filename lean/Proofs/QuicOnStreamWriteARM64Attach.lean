import Proofs.QuicOnStreamWriteARM64Tail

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

def linkedArena (a : Invocation os) := placed a.b (original a) a.x.linked
def queuedArena (a : Invocation os) := placed a.b (original a) a.x.queued

def attachLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 212, 4, [(.write,streamPtr p x + 72,8)]⟩,
   ⟨p.entry + 216, 4, [(.read,streamPtr p x + 96,8)]⟩,
   ⟨p.entry + 220, 4, [(.write,streamPtr p x + 88,8)]⟩]

theorem attach_scope (e : Loaded load a) (q : QueueFields a.b a.x) :
    Scoped os.profile a.b (attachLog a.b a.x) := by
  have size : (a.b.code os.profile).size = 288 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 212) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl q.head.hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 216) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inl q.total.hit)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 220) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl q.base.hit))) ?_
  exact Scoped.empty

theorem attach (e : Loaded load a) (q : QueueFields a.b a.x)
    (c : Control a (copyArena a) s) (live : Active a s) (off : reg s 21 = BitVec.ofNat 64 a.x.chunk)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 212) (empty : a.x.tail = 0) :
    ∃ t, Runs a (attachLog a.b a.x) s t ∧ Control a (linkedArena a) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 224 ∧ Active a t ∧ reg t 21 = BitVec.ofNat 64 a.x.chunk := by
  have p53 := c.atPC (off := 212) pc
  have dst : reg s 20 + 72 = streamPtr a.b a.x + 72 :=
    congrArg (· + 72) live.ptr
  let u54 := opf9002695 s
  have r53 := site53 e p53 (by rw [dst];exact c.frame.write e _ _ (.inl q.head.hit))
  obtain ⟨first,m1⟩ := store_at e c.frame (t := u54) (w := BitVec.ofNat 64 a.x.chunk)
    (.inl q.head.hit) (by rw [← dst,← off];rfl)
  have p54 : At a u54 216 := by
    refine ⟨?_,c.live,first⟩
    change s.pc + 4 = _
    rw [p53.pc,BitVec.add_assoc]
    rfl
  have src : reg u54 20 + 96 = streamPtr a.b a.x + 96 :=
    congrArg (· + 96) live.ptr
  obtain ⟨firstView,same⟩ := q.head.store e.geometry (orig := original a)
    (r := a.x.copied) c.view q.small m1
  have read := q.total.read e.geometry (orig := original a) (r := withHead a.x) firstView
  rw [q.headTotal] at read
  have old : u54.mem.read64 (reg u54 20 + 96) =
      BitVec.ofNat 64 a.x.written := by
    rw [src,read_word _ _ (q.total.fit e.geometry)];exact read
  let u55 := opf9403289 u54
  have r54 := site54 e p54 (by rw [src];exact first.read e _ _ (.inr (.inl q.total.hit)))
  have p55 : At a u55 220 := by
    refine ⟨?_,c.live,first⟩
    change u54.pc + 4 = _
    rw [p54.pc,BitVec.add_assoc]
    rfl
  have dest : reg u55 20 + 88 = streamPtr a.b a.x + 88 :=
    congrArg (· + 88) live.ptr
  have value : reg u55 9 = BitVec.ofNat 64 (a.x.written) := old
  let u56 := opf9002e89 u55
  have r55 := site55 e p55 (by rw [dest];exact first.write e _ _ (.inl q.base.hit))
  obtain ⟨frame,m2⟩ := store_at e first (t := u56) (w := BitVec.ofNat 64 (a.x.written))
    (.inl q.base.hit) (by rw [← dest,← value];rfl)
  have p56 : At a u56 224 := by
    refine ⟨?_,c.live,frame⟩
    change u55.pc + 4 = _
    rw [p55.pc,BitVec.add_assoc]
    rfl
  obtain ⟨view,after⟩ := q.base.store e.geometry firstView
    (w := a.x.written) (by have := q.written;omega) m2
  have spill := carry_stack e _ c (t := u56) (same.trans after)
  have linked : View a.b (bytes u56.mem) (linkedArena a) := by
    rw [linkedArena,Input.linked,if_pos empty]; exact view
  refine ⟨u56,?_,⟨frame,linked,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.event⟩,
    p56.pc,⟨live.ptr,live.count⟩,off⟩
  have run := ((r53.append r54).append r55)
  simp only [observe,List.cons_append,List.nil_append,dst,src,dest] at run
  exact run

end Quic.OnStreamWrite.ARM64
