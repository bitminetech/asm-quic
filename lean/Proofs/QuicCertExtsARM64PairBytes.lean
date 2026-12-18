import Proofs.QuicCertExtsARM64Compare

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

def pairBytesLog (b : Buffers) (d : Target) (old k : Nat) : List Event :=
  [⟨b.entry + 360,4,[(.read,inputAt b (old+k),1)]⟩,
   ⟨b.entry + 364,4,[(.read,inputAt b (d.pos+k),1)]⟩]

theorem pairBytesScope (e : Loaded load a) {d : Target} {old k : Nat} (lft : old+k < a.b.extent) (rgt : d.pos+k < a.b.extent) :
    Scoped os.profile a.b (pairBytesLog a.b d old k) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 360) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,inputAt a.b (old+k),1) from .inr (.inl (g.windowRead lft))))) ?_
  refine Scoped.cons (g.observed (d := 364) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,inputAt a.b (d.pos+k),1) from .inr (.inl (g.windowRead rgt))))) ?_
  exact Scoped.empty

theorem pairBytes (e : Loaded load a) (c : Comparing a s 360 d j old k)
    (lft : Sample a.b (original a) (old+k) x) (rgt : Sample a.b (original a) (d.pos+k) y) :
    ∃ t, Runs a (pairBytesLog a.b d old k) s t ∧ bytes t.mem = bytes s.mem ∧
      Compared a t 368 d j old k x y := by
  have look := c.search.lookup
  have key := look.key
  have h := key.measured.ready.active
  have plus (i : Nat) : inputAt a.b i + BitVec.ofNat 64 k = inputAt a.b (i+k) := by
    unfold inputAt;rw [BitVec.ofNat_add,BitVec.add_assoc]
  have p := h.atPC
  have left : reg s 10+reg s 12 = inputAt a.b (old+k) := by rw [c.left,c.index,plus]
  have right : reg s 11+reg s 12 = inputAt a.b (d.pos+k) := by rw [c.right,c.index,plus]
  let u91 := op386c694d s
  have r90 := site90 e p (by rw [left];exact Framed.read e p.frame _ _ (.inr (.inl (e.geometry.windowRead lft.fits))))
  have p91 : At a u91 364 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have second : reg u91 11+reg u91 12 = inputAt a.b (d.pos+k) := right
  let u92 := op386c696e u91
  have r91 := site91 e p91 (by rw [second];exact Framed.read e p91.frame _ _ (.inr (.inl (e.geometry.windowRead rgt.fits))))
  have p92 : At a u92 368 := by
    refine ⟨?_,p91.live,p91.frame⟩
    change u91.pc + 4 = _
    rw [p91.pc,BitVec.add_assoc]
    rfl
  have run := r90.append (r91)
  simp only [observe,left,second] at run
  have live : Live a u92 368 := ⟨p92,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩
  have held : Lookup a u92 368 d :=
    ⟨⟨⟨⟨live,key.measured.ready.base,key.measured.ready.pos,key.measured.ready.stop,key.measured.ready.table⟩,key.measured.limit,key.measured.first,key.measured.widthWord⟩,key.packedWord⟩⟩
  refine ⟨_,run,rfl,⟨⟨held,c.search.index⟩,c.left,c.right,c.index⟩,?_,?_⟩
  · change (s.mem.read8 (reg s 10+reg s 12)).setWidth 64 = _
    rw [left,sourceByte e lft h.bank]
  · change (s.mem.read8 (reg s 11+reg s 12)).setWidth 64 = _
    rw [right,sourceByte e rgt h.bank]

end Quic.CertExts.ARM64
