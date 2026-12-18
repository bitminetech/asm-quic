import Proofs.QuicCertExtsX86Answer

namespace Quic.CertExts.X86_64

open X86
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def writeLog (b : Buffers) : List Event :=
  [⟨b.entry + 872,3,[(.write,b.output,8)]⟩,
   ⟨b.entry + 875,4,[(.write,b.output+8,8)]⟩,
   ⟨b.entry + 879,4,[(.write,b.output+16,8)]⟩,
   ⟨b.entry + 883,2,[]⟩]

theorem writeResult {r : Result} (e : Loaded load a) (c : Answer a s r) :
    ∃ t, Runs a (writeLog a.b) s t ∧ Epilogue a (original a) t ∧
      t.rip = a.b.entry+885 ∧ t.regs.rax = 0 ∧
      bytes t.mem = delivered a.b (bytes s.mem) r := by
  have h := c.active
  obtain ⟨first,second,third,addr,addr16⟩ := e.geometry.outputCells
  obtain ⟨view,spill⟩ := deliveredSaved e.geometry h.bank r (fun i hi => (save_cell e i hi).read)
  have p0 := h.atPC
  let u := op49890e s
  have r0 := site210 e p0
  have ptr0 : s.regs.r14 = a.b.output := h.out
  obtain ⟨f1,m1⟩ := store_at e p0.frame (t := u) (w := flag r) (.inl first) (by
    change s.mem.writeSize .q (s.regs.r14+0) s.regs.rcx = _
    rw [ptr0,c.flagWord]; exact congrArg (fun q => s.mem.writeSize .q q (flag r)) (BitVec.add_zero _))
  have p1 : At a u 875 := by
    refine ⟨?_,p0.live,f1⟩
    change s.rip + 3 = _
    rw [p0.pc,BitVec.add_assoc];rfl
  let v := op4d894608 u
  have r1 := site211 e p1
  have ptr1 : u.regs.r14 = a.b.output := h.out
  obtain ⟨f2,m2⟩ := store_at e p1.frame (t := v) (w := lo r) (.inl second) (by
    change u.mem.writeSize .q (u.regs.r14+8) s.regs.r8 = _
    rw [ptr1,c.loWord])
  have p2 : At a v 879 := by
    refine ⟨?_,p0.live,f2⟩
    change u.rip + 4 = _
    rw [p1.pc,BitVec.add_assoc];rfl
  let w := op4d894e10 v
  have r2 := site212 e p2
  have ptr2 : v.regs.r14 = a.b.output := h.out
  obtain ⟨f3,m3⟩ := store_at e p2.frame (t := w) (w := hi r) (.inl third) (by
    change v.mem.writeSize .q (v.regs.r14+16) s.regs.r9 = _
    rw [ptr2,c.hiWord])
  have p3 : At a w 883 := by
    refine ⟨?_,p0.live,f3⟩
    change v.rip + 4 = _
    rw [p2.pc,BitVec.add_assoc];rfl
  let t := op31c0 w
  have finish := site213 e (s := w) p3
  have run := r0.append (r1.append (r2.append finish))
  simp only [observe,p0.pc,p1.pc,p2.pc,p3.pc,List.cons_append,List.nil_append,Ea.addr,Ea.offset,Regs.get,
    Size.bytes,show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,
    Bool.false_eq_true,if_false,ptr0,ptr1,ptr2] at run
  have mem : bytes t.mem = delivered a.b (bytes s.mem) r := by
    change bytes w.mem = _
    rw [m3,m2,m1];rfl
  rw [←mem] at view spill
  refine ⟨t,run,⟨f3,view,spill,p0.live,h.ambient,h.stack⟩,?_,rfl,mem⟩
  change w.rip + 2 = _
  rw [p3.pc,BitVec.add_assoc];rfl

end Quic.CertExts.X86_64
