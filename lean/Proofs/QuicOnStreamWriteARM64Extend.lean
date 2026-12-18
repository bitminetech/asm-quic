import Proofs.QuicOnStreamWriteARM64Publish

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

def extendLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 200, 4, []⟩,
   ⟨p.entry + 204, 4, [(.write,tailPtr p x,8)]⟩,
   ⟨p.entry + 208, 4, []⟩]

theorem extend_scope (e : Loaded load a) (q : QueueFields a.b a.x) (more : a.x.tail ≠ 0) :
    Scoped os.profile a.b (extendLog a.b a.x) := by
  have hit := (q.last more).1.hit
  have size : (a.b.code os.profile).size = 288 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 200) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 204) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inl hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 208) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem extend_tail (e : Loaded load a) (q : QueueFields a.b a.x)
    (c : Control a (copyArena a) s) (live : Active a s) (off : reg s 21 = BitVec.ofNat 64 a.x.chunk)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 200) (tail : reg s 9 = BitVec.ofNat 64 a.x.tail) (more : a.x.tail ≠ 0) :
    ∃ t, Runs a (extendLog a.b a.x) s t ∧ Control a (linkedArena a) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 224 ∧ Active a t ∧ reg t 21 = BitVec.ofNat 64 a.x.chunk := by
  have cell := (q.last more).1
  have p50 := c.atPC (off := 200) pc
  let u51 := op8b090269 s
  have r50 := site50 e p50
  have p51 : At a u51 204 := by
    refine ⟨?_,c.live,c.frame⟩
    change s.pc + 4 = _
    rw [p50.pc,BitVec.add_assoc]
    rfl
  have ptr : reg u51 9 = tailPtr a.b a.x := by
    change reg s 19 + reg s 9 = _
    rw [c.state,tail];rfl
  have dst : reg u51 9 + 0 = tailPtr a.b a.x := by rw [ptr];bv_omega
  have val : reg u51 21 = BitVec.ofNat 64 a.x.chunk := off
  let u52 := opf9000135 u51
  have r51 := site51 e p51 (by rw [dst];exact c.frame.write e _ _ (.inl cell.hit))
  obtain ⟨frame,m51⟩ := store_at e c.frame (t := u52) (w := BitVec.ofNat 64 a.x.chunk)
    (.inl cell.hit) (by rw [← dst,← val];rfl)
  have p52 : At a u52 208 := by
    refine ⟨?_,c.live,frame⟩
    change u51.pc + 4 = _
    rw [p51.pc,BitVec.add_assoc]
    rfl
  let u53 := op14000004 u52
  have endPC : u53.pc = (buffers a).entry + BitVec.ofNat 64 224 := by
    change u52.pc + 16 = _
    rw [p52.pc];bv_omega
  have r52 := site52 e p52
  obtain ⟨view,after⟩ := cell.store e.geometry (orig := original a)
    (r := a.x.copied) c.view q.small m51
  have spill := carry_stack e _ c (t := u53) after
  have linked : View a.b (bytes u53.mem) (linkedArena a) := by
    rw [linkedArena,Input.linked,if_neg more];exact view
  refine ⟨u53,?_,⟨frame,linked,spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,c.sp,c.state,c.event⟩,endPC,⟨live.ptr,live.count⟩,off⟩
  have run := ((r50.append r51).append r52)
  simp only [observe,List.cons_append,List.nil_append,ptr] at run
  exact run

end Quic.OnStreamWrite.ARM64
