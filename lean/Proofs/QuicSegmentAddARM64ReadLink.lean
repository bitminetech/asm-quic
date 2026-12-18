import Proofs.QuicSegmentAddARM64Bounds
import Proofs.QuicSegmentAddChain


namespace Quic.SegmentAdd.ARM64

open Arm64
open Quic.Baseline Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {m : Bytes} {pos anchor node : Nat} {ns : List Nat}

def linkLog (b : Buffers) (anchor : Nat) : List Event :=
  [⟨b.entry + 64,4,[(.read,b.state + BitVec.ofNat 64 (anchor),8)]⟩]

theorem linkScope (e : Loaded load a) (cur : Cursor a.x m pos anchor ns) :
    Scoped os.profile a.b (linkLog a.b anchor) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 296 := size os a.b
  have h := linkCell g e.input.extent cur
  refine Scoped.cons (g.observed (d := 64) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.state + BitVec.ofNat 64 (anchor),8) from .inr (.inr (.inl h))))) ?_
  exact Scoped.empty

theorem readLink (e : Loaded load a) (cur : Cursor a.x m pos anchor ns)
    (c : Iteration a s 64 m pos anchor) :
    ∃ t, Runs a (linkLog a.b anchor) s t ∧
      Linked a t m pos anchor (StreamDropRx.first ns) 68 := by
  have h := c.active
  have w := linkWord e.geometry e.input.extent cur c.arena
  have p := h.atPC
  let u17 := opf9400319 s
  have r16 := site16 e p (by rw [show ∀ a : Address, a+0 = a from fun _ => BitVec.add_zero _,c.link];exact p.frame.read e _ _ w.scope)
  have p17 : At a u17 68 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r16
  simp only [observe,c.link] at run
  refine ⟨u17,run,⟨⟨p17,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩,c.state,c.limit,c.position,c.source,c.link,c.arena⟩,?_⟩
  change s.mem.read64 (reg s 24+0) = _
  rw [show ∀ a : Address, a+0 = a from fun _ => BitVec.add_zero _,c.link]
  exact (read_word _ _ w.fit).trans w.value

end Quic.SegmentAdd.ARM64
