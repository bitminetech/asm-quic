import Proofs.QuicSegmentAddX86ReadLink
import Proofs.QuicSegmentAddX86Overlap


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

variable {m : Bytes} {pos anchor node : Nat} {ns : List Nat}

attribute [local irreducible] left lengthAt readLE

def nodeLog (b : Buffers) (node : Nat) : List Event :=
  [⟨b.entry + 71,4,[]⟩,
   ⟨b.entry + 75,4,[(.read,b.state + BitVec.ofNat 64 (node) + 8,8)]⟩,
   ⟨b.entry + 79,4,[(.read,b.state + BitVec.ofNat 64 (node) + 16,8)]⟩,
   ⟨b.entry + 83,3,[]⟩]

theorem nodeScope (e : Loaded load a) (cur : Cursor a.x m pos anchor (node :: ns)) :
    Scoped os.profile a.b (nodeLog a.b node) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 276 := size os a.b
  obtain ⟨low,high⟩ := nodeCells g e.input.extent cur
  refine Scoped.cons (g.observed (d := 71) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 75) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.state + BitVec.ofNat 64 (node) + 8,8) from .inr (.inr (.inl low))))) ?_
  refine Scoped.cons (g.observed (d := 79) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.state + BitVec.ofNat 64 (node) + 16,8) from .inr (.inr (.inl high))))) ?_
  refine Scoped.cons (g.observed (d := 83) (w := 3) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem readNode (e : Loaded load a) (cur : Cursor a.x m pos anchor (node :: ns))
    (c : Linked a s m pos anchor node 71) :
    ∃ t, Runs a (nodeLog a.b node) s t ∧ Inspect a t m pos anchor node 86 := by
  have it := c.iter
  have h := it.active
  obtain ⟨w0,w1⟩ := nodeWords e.geometry e.input.extent cur it.arena
  have p := h.atPC
  let u23 := op498d040f s
  have r22 := site22 e p
  have p23 : At a u23 75 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have addr1 : u23.regs.rax = a.b.state + BitVec.ofNat 64 node := by
    change s.regs.r15 + s.regs.rcx = _
    rw [it.state,c.successor]
  let u24 := op488b5008 u23
  have r23 := site23 e p23
  have p24 : At a u24 79 := by
    refine ⟨?_,p23.live,p23.frame⟩
    change u23.rip + 4 = _
    rw [p23.pc,BitVec.add_assoc]
    rfl
  have addr2 : u24.regs.rax = a.b.state + BitVec.ofNat 64 node := by
    change s.regs.r15 + s.regs.rcx = _
    rw [it.state,c.successor]
  let u25 := op4c8b4010 u24
  have r24 := site24 e p24
  have p25 : At a u25 83 := by
    refine ⟨?_,p24.live,p24.frame⟩
    change u24.rip + 4 = _
    rw [p24.pc,BitVec.add_assoc]
    rfl
  let u26 := op4901d0 u25
  have r25 := site25 e p25
  have p26 : At a u26 86 := by
    refine ⟨?_,p25.live,p25.frame⟩
    change u25.rip + 3 = _
    rw [p25.pc,BitVec.add_assoc]
    rfl
  have run := r22.append (r23.append (r24.append (r25)))
  simp only [observe,p.pc,p23.pc,p24.pc,p25.pc,List.cons_append,List.nil_append] at run
  simp only [Ea.addr,Ea.offset,Regs.get,Size.bytes,addr1,addr2,
    show ∀ x : Address, x + 0 = x from fun _ => BitVec.add_zero _,Bool.false_eq_true,if_false] at run
  have low : s.mem.readSize .q (u23.regs.rax+8) = BitVec.ofNat 64 (left a.x.arena node) := by
    rw [addr1]
    exact (read_word _ _ w0.fit).trans w0.value
  have len : s.mem.readSize .q (u24.regs.rax+16) = BitVec.ofNat 64 (lengthAt a.x.arena node) := by
    rw [addr2]
    exact (read_word _ _ w1.fit).trans w1.value
  refine ⟨u26,run,⟨⟨⟨p26,h.stack,h.bank,h.ambient,h.out⟩,it.state,it.limit,it.position,it.source,it.link,it.arena⟩,c.successor,c.savedNode⟩,addr1,low,?_⟩
  unfold right
  rw [BitVec.ofNat_add]
  rw [BitVec.add_comm]
  rw [←low,←len];rfl

end Quic.SegmentAdd.X86_64
