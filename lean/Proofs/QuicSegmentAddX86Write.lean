import Proofs.QuicSegmentAddX86Live
import Proofs.QuicSegmentAddDelivery


namespace Quic.SegmentAdd.X86_64

open X86
open Quic.Baseline Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}


def writeLog (b : Buffers) : List Event :=
  [⟨b.entry + 256,3,[(.write,b.outcome,8)]⟩,
   ⟨b.entry + 259,2,[]⟩]

theorem writeScope (e : Loaded load a) :
    Scoped os.profile a.b (writeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 276 := size os a.b
  refine Scoped.cons (g.observed (d := 256) (w := 3) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.outcome,8) from .inl (outputInside a.b)))) ?_
  refine Scoped.cons (g.observed (d := 259) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem writeResult (e : Loaded load a) (h : Live a s 256) {w : Address}
    (value : s.regs.rax = w) :
    ∃ t, Runs a (writeLog a.b ++ exitLog a.b) s t ∧ Done 0 a (written (bytes s.mem) a.b.outcome w) t ∧
      bytes t.mem = written (bytes s.mem) a.b.outcome w := by
  have addZero : ∀ x : Address, x + 0 = x := fun _ => BitVec.add_zero _
  have first := outputInside a.b
  have spill := resultBank e.geometry h.bank w (fun i hi => (save_cell e i hi).read)
  have p := h.atPC
  let u := op488903 s
  have r0 := site73 e p
  obtain ⟨f,eq⟩ := store_at e p.frame (t := u) (w := w) (.inl first) (by
    change s.mem.writeSize .q (s.regs.rbx+0) s.regs.rax = _
    rw [h.out,value,addZero])
  have q : At a u 259 := by
    refine ⟨?_,p.live,f⟩
    change s.rip + 3 = _
    rw [p.pc,BitVec.add_assoc];rfl
  let v := op31c0 u
  have r1 := site74 e q
  have run := r0.append r1
  simp only [observe,List.cons_append,List.nil_append,p.pc,q.pc,Ea.addr,Ea.offset,Regs.get,Size.bytes,addZero,Bool.false_eq_true,if_false,h.out] at run
  have path : Runs a (writeLog a.b) s v := run
  have mem : bytes v.mem = written (bytes s.mem) a.b.outcome w := eq
  have epi : Epilogue a (written (bytes s.mem) a.b.outcome w) v := by
    rw [← mem]
    rw [← mem] at spill
    exact ⟨f,fun _ _ => rfl,spill,p.live,h.ambient,h.stack⟩
  obtain ⟨t,exit,done,same⟩ := restore_exit (code := 0) e epi (by
    change u.rip + 2 = _
    rw [q.pc,BitVec.add_assoc];rfl) rfl
  exact ⟨t,path.append exit,done,same.trans mem⟩

end Quic.SegmentAdd.X86_64
