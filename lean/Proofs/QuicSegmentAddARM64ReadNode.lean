import Proofs.QuicSegmentAddARM64ReadLink
import Proofs.QuicSegmentAddARM64Overlap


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

attribute [local irreducible] left lengthAt readLE

def nodeLog (b : Buffers) (node : Nat) : List Event :=
  [⟨b.entry + 72,4,[]⟩,
   ⟨b.entry + 76,4,[(.read,b.state + BitVec.ofNat 64 (node) + 8,8)]⟩,
   ⟨b.entry + 80,4,[(.read,b.state + BitVec.ofNat 64 (node) + 16,8)]⟩,
   ⟨b.entry + 84,4,[]⟩]

theorem nodeScope (e : Loaded load a) (cur : Cursor a.x m pos anchor (node :: ns)) :
    Scoped os.profile a.b (nodeLog a.b node) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 296 := size os a.b
  obtain ⟨low,high⟩ := nodeCells g e.input.extent cur
  refine Scoped.cons (g.observed (d := 72) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 76) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.state + BitVec.ofNat 64 (node) + 8,8) from .inr (.inr (.inl low))))) ?_
  refine Scoped.cons (g.observed (d := 80) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.state + BitVec.ofNat 64 (node) + 16,8) from .inr (.inr (.inl high))))) ?_
  refine Scoped.cons (g.observed (d := 84) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem readNode (e : Loaded load a) (cur : Cursor a.x m pos anchor (node :: ns))
    (c : Linked a s m pos anchor node 72) :
    ∃ t, Runs a (nodeLog a.b node) s t ∧ Inspect a t m pos anchor node 88 := by
  have it := c.iter
  have h := it.active
  obtain ⟨w0,w1⟩ := nodeWords e.geometry e.input.extent cur it.arena
  have p := h.atPC
  let u19 := op8b190369 s
  have r18 := site18 e p
  have p19 : At a u19 76 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have addr1 : reg u19 9 = a.b.state + BitVec.ofNat 64 node := by
    change reg s 27 + reg s 25 = _
    rw [it.state,c.successor]
  let u20 := opf940052a u19
  have r19 := site19 e p19 (by rw [addr1];exact p.frame.read e _ _ w0.scope)
  have p20 : At a u20 80 := by
    refine ⟨?_,p19.live,p19.frame⟩
    change u19.pc + 4 = _
    rw [p19.pc,BitVec.add_assoc]
    rfl
  have addr2 : reg u20 9 = a.b.state + BitVec.ofNat 64 node := by
    change reg s 27 + reg s 25 = _
    rw [it.state,c.successor]
  let u21 := opf940092b u20
  have r20 := site20 e p20 (by rw [addr2];exact p.frame.read e _ _ w1.scope)
  have p21 : At a u21 84 := by
    refine ⟨?_,p20.live,p20.frame⟩
    change u20.pc + 4 = _
    rw [p20.pc,BitVec.add_assoc]
    rfl
  let u22 := op8b0b014b u21
  have r21 := site21 e p21
  have p22 : At a u22 88 := by
    refine ⟨?_,p21.live,p21.frame⟩
    change u21.pc + 4 = _
    rw [p21.pc,BitVec.add_assoc]
    rfl
  have run := r18.append (r19.append (r20.append (r21)))
  simp only [observe,List.cons_append,List.nil_append,addr1,addr2] at run
  have low : s.mem.read64 (reg u19 9+8) = BitVec.ofNat 64 (left a.x.arena node) := by
    rw [addr1]
    exact (read_word _ _ w0.fit).trans w0.value
  have len : s.mem.read64 (reg u20 9+16) = BitVec.ofNat 64 (lengthAt a.x.arena node) := by
    rw [addr2]
    exact (read_word _ _ w1.fit).trans w1.value
  refine ⟨u22,run,⟨⟨⟨p22,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved,h.zero⟩,it.state,it.limit,it.position,it.source,it.link,it.arena⟩,c.successor⟩,addr1,low,?_⟩
  unfold right
  rw [BitVec.ofNat_add]
  rw [←low,←len];rfl

end Quic.SegmentAdd.ARM64
