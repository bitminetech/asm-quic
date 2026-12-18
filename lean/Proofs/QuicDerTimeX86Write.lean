import Proofs.QuicDerTimeX86Answer

namespace Quic.DerTime.X86_64

open X86
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

def writeLog (b : Buffers) : List Event :=
  [⟨b.entry + 527,5,[(.read,frameBase b+64,8)]⟩,
   ⟨b.entry + 532,3,[(.write,b.output,8)]⟩,
   ⟨b.entry + 535,4,[(.write,b.output+8,8)]⟩,
   ⟨b.entry + 539,2,[]⟩]

theorem writeResult {r : Result} (e : Loaded load a) (c : Answer a s r) :
    ∃ t, Runs a (writeLog a.b) s t ∧ Epilogue a (original a) t ∧
      t.rip = a.b.entry+541 ∧ t.regs.rax = 0 ∧
      bytes t.mem = delivered a.b (bytes s.mem) r := by
  have h := c.active
  obtain ⟨first,second,addr⟩ := e.geometry.outputCells
  obtain ⟨view,spill⟩ := deliveredSaved e.geometry h.bank r (fun i hi => (save_cell e i hi).read)
  have p := h.atPC
  have rd := site136 e p
  let u := op488b542440 s
  have stored : u.regs.rdx = a.b.output := by
    change s.mem.readSize .q (s.regs.rsp+64) = _
    have fit : (frameBase a.b + 64).toNat + 8 ≤ 2^64 := subvalid e.geometry.scratch (frameStore e 64 8 (by decide) (by decide))
    rw [h.stack,read_word _ _ fit]
    have v := h.bank.pointer (by cases os <;> rfl)
    rw [stageBase] at v
    exact v
  have m : At a u 532 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 5 = _
    rw [p.pc,BitVec.add_assoc];rfl
  let v := op48890a u
  have q := site137 e m
  obtain ⟨f1,m1⟩ := store_at e m.frame (t := v) (w := r.valid) (.inl first) (by
    change u.mem.writeSize .q (u.regs.rdx+0#64) s.regs.rcx = _
    rw [stored,BitVec.add_zero,c.valid])
  have n : At a v 535 := by
    refine ⟨?_,p.live,f1⟩
    change u.rip + 3 = _
    rw [m.pc,BitVec.add_assoc];rfl
  let w := op48894208 v
  have d := site138 e n
  have ptr : v.regs.rdx = a.b.output := stored
  obtain ⟨f2,m2⟩ := store_at e f1 (t := w) (w := r.seconds) (.inl second) (by
    change v.mem.writeSize .q (v.regs.rdx+8) s.regs.rax = _
    rw [ptr,c.seconds])
  have z : At a w 539 := by
    refine ⟨?_,p.live,f2⟩
    change v.rip + 4 = _
    rw [n.pc,BitVec.add_assoc];rfl
  let t := op31c0 w
  have finish := site139 e z
  have run := rd.append (q.append (d.append finish))
  simp only [observe,p.pc,m.pc,n.pc,z.pc,List.cons_append,List.nil_append,Ea.addr,Ea.offset,Regs.get,
    Size.bytes,show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,
    Bool.false_eq_true,if_false,stored,ptr,h.stack] at run
  have mem : bytes t.mem = delivered a.b (bytes s.mem) r := by
    change bytes w.mem = _
    rw [m2,m1];rfl
  rw [←mem] at view spill
  refine ⟨t,run,⟨f2,view,spill,p.live,h.ambient,h.stack⟩,?_,rfl,mem⟩
  change w.rip + 2 = _
  rw [z.pc,BitVec.add_assoc];rfl

end Quic.DerTime.X86_64
