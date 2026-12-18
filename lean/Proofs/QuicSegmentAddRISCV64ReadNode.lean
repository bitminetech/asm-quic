import Proofs.QuicSegmentAddRISCV64ReadLink
import Proofs.QuicSegmentAddRISCV64Overlap


noncomputable section
namespace Quic.SegmentAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {m : Bytes} {pos anchor node : Nat} {ns : List Nat}

attribute [local irreducible] left lengthAt readLE

def nodeLog (b : Buffers) (node : Nat) : List Event :=
  [⟨b.entry + 72,4,[]⟩,
   ⟨b.entry + 76,4,[(.read,b.state + BitVec.ofNat 64 (node) + 8,8)]⟩,
   ⟨b.entry + 80,4,[(.read,b.state + BitVec.ofNat 64 (node) + 16,8)]⟩,
   ⟨b.entry + 84,4,[]⟩]

theorem nodeScope (e : Loaded load a) (cur : Cursor a.x m pos anchor (node :: ns)) :
    Scoped .linuxRV a.b (nodeLog a.b node) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 234 := rfl
  obtain ⟨low,high⟩ := nodeCells g e.input.extent cur
  refine Scoped.cons (g.observed (d := 72) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 76) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,a.b.state + BitVec.ofNat 64 (node) + 8,8) from .inr (.inr (.inl low))))) ?_
  refine Scoped.cons (g.observed (d := 80) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,a.b.state + BitVec.ofNat 64 (node) + 16,8) from .inr (.inr (.inl high))))) ?_
  refine Scoped.cons (g.observed (d := 84) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem readNode (e : Loaded load a) (cur : Cursor a.x m pos anchor (node :: ns))
    (c : Linked a s m pos anchor node 72) :
    ∃ t, Runs a (nodeLog a.b node) s t ∧ Inspect a t m pos anchor node 86 := by
  have it := c.iter
  have h := it.active
  obtain ⟨w0,w1⟩ := nodeWords e.geometry e.input.extent cur it.arena
  have p26 : At (a := a) load s 72 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have lhs26 : HasWord s 25 (a.b.state) := it.state
  have rhs26 : HasWord s 23 (BitVec.ofNat 64 node) := c.successor
  obtain ⟨r26,p27⟩ := one_add e p26 (by decide) (lhs := 25) (rhs := 23) (dst := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs26 rhs26 rfl
  let u27 := regStep load.actualEntry 72 s 5 (a.b.state + BitVec.ofNat 64 node)
  change At (a := a) load u27 76 at p27
  have x27 : HasWord u27 5 (a.b.state + BitVec.ofNat 64 node) := word_set (n := 5) (validReg _ (by decide)) _
  have val27 : mappedBytes (mapping a u27) (a.b.state + BitVec.ofNat 64 (node) + 8) 8 = (BitVec.ofNat 64 (left a.x.arena node)) :=
    (mappedWord (m := bytes a s) w0.fit rfl).trans w0.value
  obtain ⟨r27,p28⟩ := one_load8 e p27 (by decide) (src := 5) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ x27 8 rfl
    (a.b.state + BitVec.ofNat 64 (node) + 8) rfl ⟨by decide,w0.align,w0.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val27] at r27 p28
  have see27 : reg u27 .x5 = a.b.state + BitVec.ofNat 64 node := by
    have val : u27.regs.get? .x5 = some (a.b.state + BitVec.ofNat 64 node) := x27
    simp [reg,val]
  let u28 := regStep load.actualEntry 76 u27 6 (BitVec.ofNat 64 (left a.x.arena node))
  change At (a := a) load u28 80 at p28
  have x28 : HasWord u28 5 (a.b.state + BitVec.ofNat 64 node) := (word_set (n := 5) (validReg _ (by decide)) _).regKeep (by decide)
  have val28 : mappedBytes (mapping a u28) (a.b.state + BitVec.ofNat 64 (node) + 16) 8 = (BitVec.ofNat 64 (lengthAt a.x.arena node)) :=
    (mappedWord (m := bytes a s) w1.fit rfl).trans w1.value
  obtain ⟨r28,p29⟩ := one_load8 e p28 (by decide) (src := 5) (dst := 7)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ x28 16 rfl
    (a.b.state + BitVec.ofNat 64 (node) + 16) rfl ⟨by decide,w1.align,w1.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val28] at r28 p29
  have see28 : reg u28 .x5 = a.b.state + BitVec.ofNat 64 node := by
    have val : u28.regs.get? .x5 = some (a.b.state + BitVec.ofNat 64 node) := x28
    simp [reg,val]
  let u29 := regStep load.actualEntry 80 u28 7 (BitVec.ofNat 64 (lengthAt a.x.arena node))
  change At (a := a) load u29 84 at p29
  have lhs29 : HasWord u29 7 (BitVec.ofNat 64 (lengthAt a.x.arena node)) := word_set (n := 7) (validReg _ (by decide)) _
  have rhs29 : HasWord u29 6 (BitVec.ofNat 64 (left a.x.arena node)) := (word_set (n := 6) (validReg _ (by decide)) _).regKeep (by decide)
  obtain ⟨r29,p30⟩ := one_add e p29 (by decide) (lhs := 7) (rhs := 6) (dst := 7)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ lhs29 rhs29 rfl
  let u30 := regStep load.actualEntry 84 u29 7 (BitVec.ofNat 64 (lengthAt a.x.arena node) + BitVec.ofNat 64 (left a.x.arena node))
  change At (a := a) load u30 86 at p30
  have run := r26.append (r27.append (r28.append r29))
  simp only [observe,e.width,List.cons_append,List.nil_append,see27,see28] at run
  refine ⟨u30,?_,⟨⟨⟨?_,h.frame.mem p30.frame rfl,?_,h.bank,?_⟩,?_,?_,?_,?_,?_,it.arena⟩,?_⟩,?_,?_,?_⟩
  · unfold nodeLog
    rw [e.entry];exact run
  · rw [e.entry];exact p30.pc
  · exact ((((h.stack).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((((h.out).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((((it.state).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((((it.limit).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((((it.position).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((((it.source).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((((it.link).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((((c.successor).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact (((word_set (n := 5) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  · exact ((word_set (n := 6) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)
  · rw [right,BitVec.ofNat_add,BitVec.add_comm]
    exact word_set (n := 7) (validReg _ (by decide)) _

end Quic.SegmentAdd.RISCV64
