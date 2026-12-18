import Proofs.QuicCertExtsARM64RowChecks

namespace Quic.CertExts.ARM64

open Arm64
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}



variable {d : Target} {j old len k : Nat} {x y : UInt8}

def rowLog (b : Buffers) (os : OS) (j : Nat) : List Event :=
  [⟨b.entry + 328,4,[(.read,rowAt os.profile b j,2)]⟩,
   ⟨b.entry + 332,4,[(.read,rowAt os.profile b j + 2,2)]⟩,
   ⟨b.entry + 336,4,[]⟩]

theorem rowScope (e : Loaded load a) {j : Nat} (lt : j < 292) :
    Scoped os.profile a.b (rowLog a.b os j) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 328) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,rowAt os.profile a.b j,2) from .inr (.inr (cells g lt).1.stack)))) ?_
  refine Scoped.cons (g.observed (d := 332) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,rowAt os.profile a.b j + 2,2) from .inr (.inr (cells g lt).2.stack)))) ?_
  refine Scoped.cons (g.observed (d := 336) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem readRow (e : Loaded load a) (c : Searching a s 328 d j) (lt : j < 292)
    (first : readLE (bytes s.mem) ((a.b.stage os.profile).toNat + 96 + 4*j) 2 = old)
    (size : readLE (bytes s.mem) ((a.b.stage os.profile).toNat + 96 + 4*j + 2) 2 = len) :
    ∃ t, Runs a (rowLog a.b os j) s t ∧ bytes t.mem = bytes s.mem ∧
      Selected a t 340 d (j+1) old len := by
  have look := c.lookup
  have key := look.key
  have h := key.measured.ready.active
  obtain ⟨left,right⟩ := cells e.geometry lt
  have p := h.atPC
  let u83 := op7940012a s
  have r82 := site82 e p (by rw [c.index];exact Framed.read e p.frame _ _ (.inr (.inr left.stack)))
  have p83 : At a u83 332 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have index2 : reg u83 9 = rowAt os.profile a.b j := c.index
  let u84 := op7940052b u83
  have r83 := site83 e p83 (by rw [index2];exact Framed.read e p83.frame _ _ (.inr (.inr right.stack)))
  have p84 : At a u84 336 := by
    refine ⟨?_,p83.live,p83.frame⟩
    change u83.pc + 4 = _
    rw [p83.pc,BitVec.add_assoc]
    rfl
  let u85 := op91001129 u84
  have r84 := site84 e p84
  have p85 : At a u85 340 := by
    refine ⟨?_,p84.live,p84.frame⟩
    change u84.pc + 4 = _
    rw [p84.pc,BitVec.add_assoc]
    rfl
  have run := r82.append (r83.append (r84))
  simp only [observe,c.index,index2] at run
  have live : Live a u85 340 := ⟨p85,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  have held : Lookup a u85 340 d :=
    ⟨⟨⟨⟨live,key.measured.ready.base,key.measured.ready.pos,key.measured.ready.stop,key.measured.ready.table⟩,key.measured.limit,key.measured.first,key.measured.widthWord⟩,key.packedWord⟩⟩
  refine ⟨u85,run,rfl,⟨held,?_⟩,?_,?_⟩
  · change reg s 9+4 = _
    rw [c.index];exact rowNext _ _ _
  · change (s.mem.read16 (reg s 9)).setWidth 64 = _
    rw [c.index];exact readCell (s := s) e left first
  · change (s.mem.read16 (reg s 9 + 2)).setWidth 64 = _
    rw [c.index];exact readCell (s := s) e right size

end Quic.CertExts.ARM64
