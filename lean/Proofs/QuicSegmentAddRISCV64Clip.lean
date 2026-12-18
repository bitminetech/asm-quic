import Proofs.QuicSegmentAddRISCV64Traverse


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


variable {pos anchor node : Nat} {m : Bytes}

structure Chosen (a : Invocation) (s : RAMMachine) (m : Bytes) (g : Gap) : Prop where
  link : Linked a s m g.start g.link g.successor 118
  stop : HasWord s 24 (BitVec.ofNat 64 g.stop)

def tailLog (b : Buffers) : List Event :=
  [⟨b.entry + 116,4,[]⟩]

theorem tailScope (e : Loaded load a) :
    Scoped .linuxRV a.b (tailLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 234 := rfl
  refine Scoped.cons (g.observed (d := 116) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem tailChoice (e : Loaded load a) (l : Linked a s m pos anchor node 116) :
    ∃ t, Runs a (tailLog a.b) s t ∧ Chosen a t m ⟨anchor,node,pos,a.x.request.stop⟩ := by
  have it := l.iter
  have h := it.active
  have p40 : At (a := a) load s 116 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have rhs40 : HasWord s 21 (BitVec.ofNat 64 a.x.request.stop) := it.limit
  obtain ⟨r40,p41⟩ := one_add e p40 (by decide) (lhs := 0) (rhs := 21) (dst := 24)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs40 rfl
  rw [show (0 : Address) + (BitVec.ofNat 64 a.x.request.stop) = BitVec.ofNat 64 a.x.request.stop from BitVec.zero_add _] at r40 p41
  let u41 := regStep load.actualEntry 116 s 24 (BitVec.ofNat 64 a.x.request.stop)
  change At (a := a) load u41 118 at p41
  have run := r40
  simp only [observe,e.width,List.cons_append,List.nil_append] at run
  refine ⟨u41,?_,⟨⟨⟨?_,h.frame.mem p41.frame rfl,?_,h.bank,?_⟩,?_,?_,?_,?_,?_,it.arena⟩,?_⟩,word_set (validReg _ (by decide)) _⟩
  · unfold tailLog
    rw [e.entry];exact run
  · rw [e.entry];exact p41.pc
  · exact (h.stack).regKeep (by decide)
  · exact (h.out).regKeep (by decide)
  · exact (it.state).regKeep (by decide)
  · exact (it.limit).regKeep (by decide)
  · exact (it.position).regKeep (by decide)
  · exact (it.source).regKeep (by decide)
  · exact (it.link).regKeep (by decide)
  · exact (l.successor).regKeep (by decide)

def clipLog (b : Buffers) : List Event :=
  [⟨b.entry + 110,2,[]⟩,
   ⟨b.entry + 112,4,[]⟩]

theorem clipScope (e : Loaded load a) :
    Scoped .linuxRV a.b (clipLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 234 := rfl
  refine Scoped.cons (g.observed (d := 110) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 112) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

attribute [local irreducible] left readLE

set_option maxHeartbeats 460000 in
theorem clipChoice (e : Loaded load a) (c : Inspect a s m pos anchor node 110)
    (high : left a.x.arena node < 2^64) :
    ∃ t, Runs a (if left a.x.arena node ≤ a.x.request.stop then clipLog a.b else clipLog a.b ++ tailLog a.b) s t ∧
      Chosen a t m ⟨anchor,node,pos,min a.x.request.stop (left a.x.arena node)⟩ := by
  have l := c.link
  have it := l.iter
  have h := it.active
  have p38 : At (a := a) load s 110 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have rhs38 : HasWord s 6 (BitVec.ofNat 64 (left a.x.arena node)) := c.low
  obtain ⟨r38,p39⟩ := one_add e p38 (by decide) (lhs := 0) (rhs := 6) (dst := 24)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl rhs38 rfl
  rw [show (0 : Address) + (BitVec.ofNat 64 (left a.x.arena node)) = BitVec.ofNat 64 (left a.x.arena node) from BitVec.zero_add _] at r38 p39
  let u39 := regStep load.actualEntry 110 s 24 (BitVec.ofNat 64 (left a.x.arena node))
  change At (a := a) load u39 112 at p39
  obtain ⟨q,f⟩ := one_branch e p39 (by decide) (lhs := 21) (rhs := 6) (target := 118)
    .ge 6 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (it.limit.regKeep (by decide)) (c.low.regKeep (by decide))
    rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,BitVec.toNat_ofNat,Nat.mod_eq_of_lt high,
    Nat.mod_eq_of_lt (stopBound e),decide_eq_true_eq] at q f
  have run := r38.append q
  simp only [observe,e.width,List.cons_append,List.nil_append] at run
  have path : Runs a (clipLog a.b) s (if left a.x.arena node ≤ a.x.request.stop then
      jumpStep load.actualEntry 112 u39 (address load.actualEntry 118) else skipStep load.actualEntry 112 u39) := by
    unfold clipLog
    rw [e.entry];exact run
  by_cases take : left a.x.arena node ≤ a.x.request.stop
  · rw [if_pos take] at path f ⊢
    rw [if_pos take] at f
    have link : Linked a (jumpStep load.actualEntry 112 u39 (address load.actualEntry 118)) m pos anchor node 118 := by
      refine ⟨⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,?_,?_,?_,?_,?_,it.arena⟩,?_⟩
      · rw [e.entry];exact f.pc
      · exact jump_keeps ((h.stack).regKeep (by decide)) (by decide) (by decide)
      · exact jump_keeps ((h.out).regKeep (by decide)) (by decide) (by decide)
      · exact jump_keeps ((it.state).regKeep (by decide)) (by decide) (by decide)
      · exact jump_keeps ((it.limit).regKeep (by decide)) (by decide) (by decide)
      · exact jump_keeps ((it.position).regKeep (by decide)) (by decide) (by decide)
      · exact jump_keeps ((it.source).regKeep (by decide)) (by decide) (by decide)
      · exact jump_keeps ((it.link).regKeep (by decide)) (by decide) (by decide)
      · exact jump_keeps ((l.successor).regKeep (by decide)) (by decide) (by decide)
    rw [Nat.min_eq_right take]
    have set : HasWord u39 24 (BitVec.ofNat 64 (left a.x.arena node)) := word_set (n := 24) (validReg _ (by decide)) _
    have kept := jump_keeps (base := load.actualEntry) (off := 112) (dest := address load.actualEntry 118) set (by decide) (by decide)
    exact ⟨_,path,link,kept⟩
  · rw [if_neg take] at path f ⊢
    rw [if_neg take] at f
    have link : Linked a (skipStep load.actualEntry 112 u39) m pos anchor node 116 := by
      refine ⟨⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,?_,?_,?_,?_,?_,it.arena⟩,?_⟩
      · rw [e.entry];exact f.pc
      · exact skip_keeps ((h.stack).regKeep (by decide)) (by decide) (by decide)
      · exact skip_keeps ((h.out).regKeep (by decide)) (by decide) (by decide)
      · exact skip_keeps ((it.state).regKeep (by decide)) (by decide) (by decide)
      · exact skip_keeps ((it.limit).regKeep (by decide)) (by decide) (by decide)
      · exact skip_keeps ((it.position).regKeep (by decide)) (by decide) (by decide)
      · exact skip_keeps ((it.source).regKeep (by decide)) (by decide) (by decide)
      · exact skip_keeps ((it.link).regKeep (by decide)) (by decide) (by decide)
      · exact skip_keeps ((l.successor).regKeep (by decide)) (by decide) (by decide)
    rw [Nat.min_eq_left (by omega)]
    obtain ⟨t,next,d⟩ := tailChoice e link
    exact ⟨t,path.append next,d⟩

end Quic.SegmentAdd.RISCV64
