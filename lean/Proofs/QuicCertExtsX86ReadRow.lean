import Proofs.QuicCertExtsX86RowChecks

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



variable {d : Target} {j old len k : Nat} {x y : UInt8}

def rowLog (b : Buffers) (os : OS) (j : Nat) : List Event :=
  [⟨b.entry + 415,4,[(.read,rowAt os.profile b j,2)]⟩,
   ⟨b.entry + 419,5,[(.read,rowAt os.profile b j + 2,2)]⟩,
   ⟨b.entry + 424,4,[]⟩]

theorem rowScope (e : Loaded load a) {j : Nat} (lt : j < 292) :
    Scoped os.profile a.b (rowLog a.b os j) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 415) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,rowAt os.profile a.b j,2) from .inr (.inr (cells g lt).1.stack)))) ?_
  refine Scoped.cons (g.observed (d := 419) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,rowAt os.profile a.b j + 2,2) from .inr (.inr (cells g lt).2.stack)))) ?_
  refine Scoped.cons (g.observed (d := 424) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem readRow (e : Loaded load a) (c : Searching a s 415 d j) (lt : j < 292)
    (first : readLE (bytes s.mem) ((a.b.stage os.profile).toNat + 96 + 4*j) 2 = old)
    (size : readLE (bytes s.mem) ((a.b.stage os.profile).toNat + 96 + 4*j + 2) 2 = len) :
    ∃ t, Runs a (rowLog a.b os j) s t ∧ bytes t.mem = bytes s.mem ∧
      Selected a t 428 d (j+1) old len := by
  have look := c.lookup
  have key := look.key
  have h := key.measured.ready.active
  obtain ⟨left,right⟩ := cells e.geometry lt
  have p := h.atPC
  let u100 := op480fb708 s
  have r99 := site99 e p
  have p100 : At a u100 419 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have index2 : u100.regs.rax = rowAt os.profile a.b j := c.index
  let u101 := op480fb75002 u100
  have r100 := site100 e p100
  have p101 : At a u101 424 := by
    refine ⟨?_,p100.live,p100.frame⟩
    change u100.rip + 5 = _
    rw [p100.pc,BitVec.add_assoc]
    rfl
  let u102 := op4883c004 u101
  have r101 := site101 e p101
  have p102 : At a u102 428 := by
    refine ⟨?_,p101.live,p101.frame⟩
    change u101.rip + 4 = _
    rw [p101.pc,BitVec.add_assoc]
    rfl
  have run := r99.append (r100.append (r101))
  simp only [observe,p.pc,p100.pc,p101.pc,List.cons_append,List.nil_append] at run
  simp only [Ea.addr,Ea.offset,Regs.get,Size.bytes,Bool.false_eq_true,if_false,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,c.index,index2] at run
  have live : Live a u102 428 := ⟨p102,h.stack,h.bank,h.ambient,h.out⟩
  have held : Lookup a u102 428 d :=
    ⟨⟨⟨⟨live,key.measured.ready.base,key.measured.ready.pos,key.measured.ready.stop,key.measured.ready.table⟩,key.measured.limit,key.measured.first,key.measured.widthWord⟩,key.packedWord⟩,look.firstReg,look.sizeReg⟩
  refine ⟨u102,run,rfl,⟨held,?_⟩,?_,?_⟩
  · change s.regs.rax+4 = _
    rw [c.index];exact rowNext _ _ _
  · change Value.trunc .w (s.mem.readSize .w s.regs.rax) = _
    rw [c.index];exact readCell (s := s) e left first
  · change Value.trunc .w (s.mem.readSize .w (s.regs.rax + 2)) = _
    rw [c.index];exact readCell (s := s) e right size

end Quic.CertExts.X86_64
