import Proofs.QuicOnStreamWriteX86Attach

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

def publishLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 243, 4, [(.write,streamPtr p x + 80,8)]⟩,
   ⟨p.entry + 247, 4, [(.read,streamPtr p x + 96,8),(.write,streamPtr p x + 96,8)]⟩,
   ⟨p.entry + 251, 2, []⟩]

theorem publish_scope (e : Loaded load a) (q : QueueFields a.b a.x) :
    Scoped os.profile a.b (publishLog a.b a.x) := by
  have size : (a.b.code os.profile).size = 290 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 243) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl q.tail.hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 247) (w := 4) (by rw [size];decide) (by decide) (by
    intro op hop
    rcases List.mem_cons.mp hop with rfl|h
    · exact .inr (.inl q.total.hit)
    · obtain rfl := List.mem_singleton.mp h
      exact .inl q.total.hit)) ?_
  refine Scoped.cons (e.geometry.observed (d := 251) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem publish (e : Loaded load a) (q : QueueFields a.b a.x)
    (c : Control a (linkedArena a) s) (live : Active a s) (off : s.regs.r12 = BitVec.ofNat 64 a.x.chunk)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 243) :
    ∃ t, Runs a (publishLog a.b a.x) s t ∧ Control a (queuedArena a) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 277 := by
  have p59 := c.atPC (off := 243) pc
  have dst : s.regs.rbp + 80 = streamPtr a.b a.x + 80 :=
    congrArg (· + 80) live.ptr
  let u60 := op4c896550 s
  have r59 := site59 e p59
  obtain ⟨first,m1⟩ := store_at e c.frame (t := u60) (w := BitVec.ofNat 64 a.x.chunk)
    (.inl q.tail.hit) (by rw [← dst,← off];rfl)
  have p60 : At a u60 247 := by
    refine ⟨?_,c.live,first⟩
    change s.rip + 4 = _
    rw [p59.pc,BitVec.add_assoc]
    rfl
  have src : u60.regs.rbp + 96 = streamPtr a.b a.x + 96 :=
    congrArg (· + 96) live.ptr
  obtain ⟨firstView,same⟩ := q.tail.store e.geometry (orig := original a)
    (r := a.x.linked) c.view q.small m1
  have read := q.total.read e.geometry (orig := original a) (r := withTail a.x) firstView
  rw [q.tailTotal] at read
  have old : u60.mem.readSize .q (u60.regs.rbp + 96) =
      BitVec.ofNat 64 a.x.written := by
    rw [src,read_word _ _ (q.total.fit e.geometry)];exact read
  have dest : u60.regs.rbp + 96 = streamPtr a.b a.x + 96 :=
    congrArg (· + 96) live.ptr
  have value : u60.mem.readSize .q (u60.regs.rbp+96) + u60.regs.rbx = BitVec.ofNat 64 (a.x.written + a.x.count) := by
    rw [BitVec.ofNat_add]
    exact (congrArg (· + s.regs.rbx) old).trans (congrArg (BitVec.ofNat 64 a.x.written + ·) live.count)
  let u61 := op48015d60 u60
  have r60 := site60 e p60
  obtain ⟨frame,m2⟩ := store_at e first (t := u61) (w := BitVec.ofNat 64 (a.x.written + a.x.count))
    (.inl q.total.hit) (by rw [← dest,← value];rfl)
  have p61 : At a u61 251 := by
    refine ⟨?_,c.live,frame⟩
    change u60.rip + 4 = _
    rw [p60.pc,BitVec.add_assoc]
    rfl
  have r61 := site61 e p61 (by rw [p61.pc,show (buffers a).entry + BitVec.ofNat 64 251 + 2 + 24 = a.b.entry + 277 by unfold buffers;bv_omega];exact finish_pc e)
  let u62 := opeb18 u61
  have donePC : u62.rip = (buffers a).entry + BitVec.ofNat 64 277 := by
    change u61.rip + 2 + 24 = _
    rw [p61.pc];bv_omega
  obtain ⟨view,after⟩ := q.total.store e.geometry firstView
    q.written m2
  obtain ⟨spill,event⟩ := carry_stack e _ c (t := u62) (same.trans after)
  refine ⟨u62,?_,⟨frame,view,spill,c.live,c.ambient,c.reserved,c.sp,c.state,event⟩,
    donePC⟩
  have run := ((r59.append r60).append r61)
  simp only [observe,List.cons_append,List.nil_append,p59.pc,p60.pc,p61.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,dst,src,dest,show s.regs.rbp + 0 = s.regs.rbp by bv_omega,show u60.regs.rbp + 0 = u60.regs.rbp by bv_omega] at run
  exact run

end Quic.OnStreamWrite.X86_64
