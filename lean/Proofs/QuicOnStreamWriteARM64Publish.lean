import Proofs.QuicOnStreamWriteARM64Attach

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

def publishLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 224, 4, [(.write,streamPtr p x + 80,8)]⟩,
   ⟨p.entry + 228, 4, [(.read,streamPtr p x + 96,8)]⟩,
   ⟨p.entry + 232, 4, []⟩,
   ⟨p.entry + 236, 4, [(.write,streamPtr p x + 96,8)]⟩,
   ⟨p.entry + 240, 4, []⟩]

theorem publish_scope (e : Loaded load a) (q : QueueFields a.b a.x) :
    Scoped os.profile a.b (publishLog a.b a.x) := by
  have size : (a.b.code os.profile).size = 288 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 224) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl q.tail.hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 228) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inl q.total.hit)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 232) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 236) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl q.total.hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 240) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem publish (e : Loaded load a) (q : QueueFields a.b a.x)
    (c : Control a (linkedArena a) s) (live : Active a s) (off : reg s 21 = BitVec.ofNat 64 a.x.chunk)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 224) :
    ∃ t, Runs a (publishLog a.b a.x) s t ∧ Control a (queuedArena a) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 264 := by
  have p56 := c.atPC (off := 224) pc
  have dst : reg s 20 + 80 = streamPtr a.b a.x + 80 :=
    congrArg (· + 80) live.ptr
  let u57 := opf9002a95 s
  have r56 := site56 e p56 (by rw [dst];exact c.frame.write e _ _ (.inl q.tail.hit))
  obtain ⟨first,m1⟩ := store_at e c.frame (t := u57) (w := BitVec.ofNat 64 a.x.chunk)
    (.inl q.tail.hit) (by rw [← dst,← off];rfl)
  have p57 : At a u57 228 := by
    refine ⟨?_,c.live,first⟩
    change s.pc + 4 = _
    rw [p56.pc,BitVec.add_assoc]
    rfl
  have src : reg u57 20 + 96 = streamPtr a.b a.x + 96 :=
    congrArg (· + 96) live.ptr
  obtain ⟨firstView,same⟩ := q.tail.store e.geometry (orig := original a)
    (r := a.x.linked) c.view q.small m1
  have read := q.total.read e.geometry (orig := original a) (r := withTail a.x) firstView
  rw [q.tailTotal] at read
  have old : u57.mem.read64 (reg u57 20 + 96) =
      BitVec.ofNat 64 a.x.written := by
    rw [src,read_word _ _ (q.total.fit e.geometry)];exact read
  let u58 := opf9403289 u57
  have r57 := site57 e p57 (by rw [src];exact first.read e _ _ (.inr (.inl q.total.hit)))
  have p58 : At a u58 232 := by
    refine ⟨?_,c.live,first⟩
    change u57.pc + 4 = _
    rw [p57.pc,BitVec.add_assoc]
    rfl
  let u59 := op8b180129 u58
  have r58 := site58 e p58
  have p59 : At a u59 236 := by
    refine ⟨?_,c.live,first⟩
    change u58.pc + 4 = _
    rw [p58.pc,BitVec.add_assoc]
    rfl
  have dest : reg u59 20 + 96 = streamPtr a.b a.x + 96 :=
    congrArg (· + 96) live.ptr
  have value : reg u59 9 = BitVec.ofNat 64 (a.x.written + a.x.count) := by
    rw [BitVec.ofNat_add]
    exact (congrArg (· + reg s 24) old).trans (congrArg (BitVec.ofNat 64 a.x.written + ·) live.count)
  let u60 := opf9003289 u59
  have r59 := site59 e p59 (by rw [dest];exact first.write e _ _ (.inl q.total.hit))
  obtain ⟨frame,m2⟩ := store_at e first (t := u60) (w := BitVec.ofNat 64 (a.x.written + a.x.count))
    (.inl q.total.hit) (by rw [← dest,← value];rfl)
  have p60 : At a u60 240 := by
    refine ⟨?_,c.live,frame⟩
    change u59.pc + 4 = _
    rw [p59.pc,BitVec.add_assoc]
    rfl
  have r60 := site60 e p60
  let u61 := op14000006 u60
  have donePC : u61.pc = (buffers a).entry + BitVec.ofNat 64 264 := by
    change u60.pc + 24 = _
    rw [p60.pc];bv_omega
  obtain ⟨view,after⟩ := q.total.store e.geometry firstView
    q.written m2
  have spill := carry_stack e _ c (t := u61) (same.trans after)
  refine ⟨u61,?_,⟨frame,view,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.event⟩,
    donePC⟩
  have run := ((((r56.append r57).append r58).append r59).append r60)
  simp only [observe,List.cons_append,List.nil_append,dst,src,dest] at run
  exact run

end Quic.OnStreamWrite.ARM64
