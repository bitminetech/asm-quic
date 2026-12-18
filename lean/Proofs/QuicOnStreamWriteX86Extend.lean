import Proofs.QuicOnStreamWriteX86Publish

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

def extendLog (p : Buffers) (x : Input) : List Event :=
  [⟨p.entry + 224, 5, [(.write,tailPtr p x,8)]⟩,
   ⟨p.entry + 229, 2, []⟩]

theorem extend_scope (e : Loaded load a) (q : QueueFields a.b a.x) (more : a.x.tail ≠ 0) :
    Scoped os.profile a.b (extendLog a.b a.x) := by
  have hit := (q.last more).1.hit
  have size : (a.b.code os.profile).size = 290 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 224) (w := 5) (by rw [size];decide) (by decide) (singleAccess (.inl hit))) ?_
  refine Scoped.cons (e.geometry.observed (d := 229) (w := 2) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem extend_tail (e : Loaded load a) (q : QueueFields a.b a.x)
    (c : Control a (copyArena a) s) (live : Active a s) (off : s.regs.r12 = BitVec.ofNat 64 a.x.chunk)
    (pc : s.rip = (buffers a).entry + BitVec.ofNat 64 224) (tail : s.regs.rax = BitVec.ofNat 64 a.x.tail) (more : a.x.tail ≠ 0) :
    ∃ t, Runs a (extendLog a.b a.x) s t ∧ Control a (linkedArena a) t ∧
      t.rip = (buffers a).entry + BitVec.ofNat 64 243 ∧ Active a t ∧ t.regs.r12 = BitVec.ofNat 64 a.x.chunk := by
  have cell := (q.last more).1
  have p54 := c.atPC (off := 224) pc
  have ptr : s.regs.r13 + s.regs.rax = tailPtr a.b a.x := by
    change s.regs.r13 + s.regs.rax = _
    rw [c.state,tail];rfl
  have dst : s.regs.r13 + s.regs.rax + 0 = tailPtr a.b a.x := by rw [ptr];bv_omega
  have val : s.regs.r12 = BitVec.ofNat 64 a.x.chunk := off
  let u55 := op4d89640500 s
  have r54 := site54 e p54
  obtain ⟨frame,m54⟩ := store_at e c.frame (t := u55) (w := BitVec.ofNat 64 a.x.chunk)
    (.inl cell.hit) (by rw [← dst,← val];rfl)
  have p55 : At a u55 229 := by
    refine ⟨?_,c.live,frame⟩
    change s.rip + 5 = _
    rw [p54.pc,BitVec.add_assoc]
    rfl
  let u56 := opeb0c u55
  have endPC : u56.rip = (buffers a).entry + BitVec.ofNat 64 243 := by
    change u55.rip + 2 + 12 = _
    rw [p55.pc];bv_omega
  have r55 := site55 e p55 (by rw [show u55.rip+2+12 = a.b.entry+243 from endPC]; exact join_pc e)
  obtain ⟨view,after⟩ := cell.store e.geometry (orig := original a)
    (r := a.x.copied) c.view q.small m54
  obtain ⟨spill,event⟩ := carry_stack e _ c (t := u56) after
  have linked : View a.b (bytes u56.mem) (linkedArena a) := by
    rw [linkedArena,Input.linked,if_neg more];exact view
  refine ⟨u56,?_,⟨frame,linked,spill,c.live,c.ambient,c.reserved,c.sp,c.state,event⟩,endPC,⟨live.ptr,live.count⟩,off⟩
  have run := (r54.append r55)
  simp only [observe,List.cons_append,List.nil_append,p54.pc,p55.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,show s.regs.rax * Scale.s1.toVal = s.regs.rax by change s.regs.rax * 1 = _;bv_omega,dst] at run
  exact run

end Quic.OnStreamWrite.X86_64
