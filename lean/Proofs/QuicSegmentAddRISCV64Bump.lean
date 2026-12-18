import Proofs.QuicSegmentAddRISCV64TransferByte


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

def bumpLog (b : Buffers) : List Event :=
  [⟨b.entry + 176,4,[]⟩,
   ⟨b.entry + 178,2,[]⟩,
   ⟨b.entry + 180,4,[]⟩,
   ⟨b.entry + 182,4,[]⟩]

theorem bumpScope (e : Loaded load a) :
    Scoped .linuxRV a.b (bumpLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 234 := rfl
  refine Scoped.cons (g.observed (d := 176) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 178) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 180) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 182) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

variable {m : Bytes} {g : Gap} {node i : Nat}

theorem countStep (lt : i < g.length) :
    BitVec.ofNat 64 (g.length - i) - 1 = BitVec.ofNat 64 (g.length - (i+1)) := by
  have eq : g.length - i = (g.length - (i+1)) + 1 := by omega
  rw [eq,BitVec.ofNat_add]
  exact BitVec.add_sub_cancel _ _

theorem countTest (room : Space a.b a.x.request g node) :
    (BitVec.ofNat 64 (g.length - (i+1)) ≠ 0#64) ↔ i+1 < g.length := by
  have fit : g.length - (i+1) < 2^64 := Nat.lt_of_le_of_lt (Nat.sub_le _ _) room.lengthFits
  simp only [Ne,←BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  change ¬ g.length - (i+1) = 0 ↔ _
  omega

theorem bump (e : Loaded load a) (room : Space a.b a.x.request g node) (lt : i < g.length)
    (c : CopyAt a s 176 m g node i (i+1)) :
    ∃ t, Runs a (bumpLog a.b) s t ∧
      CopyAt a t (if i+1 < g.length then 168 else 186) m g node (i+1) (i+1) := by
  have h := c.active
  have src : readPtr a.b a.x.request g i + 1 = readPtr a.b a.x.request g (i+1) := by
    rw [readPtr,readPtr,BitVec.add_assoc,BitVec.ofNat_add];rfl
  have dst : writePtr a.b node i + 1 = writePtr a.b node (i+1) := by
    rw [writePtr,writePtr,BitVec.ofNat_add,BitVec.add_assoc (recordPtr a.b node + 24)];rfl
  have p60 : At (a := a) load s 176 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have lhs60 : HasWord s 20 (readPtr a.b a.x.request g i) := c.source
  obtain ⟨r60,p61⟩ := one_addi e p60 (by decide) (src := 20) (dst := 20) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs60 1 rfl
  let u61 := regStep load.actualEntry 176 s 20 (readPtr a.b a.x.request g i + 1)
  change At (a := a) load u61 178 at p61
  have lhs61 : HasWord u61 5 (writePtr a.b node i) := (c.dest).regKeep (by decide)
  obtain ⟨r61,p62⟩ := one_addi e p61 (by decide) (src := 5) (dst := 5) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs61 1 rfl
  let u62 := regStep load.actualEntry 178 u61 5 (writePtr a.b node i + 1)
  change At (a := a) load u62 180 at p62
  have lhs62 : HasWord u62 6 (BitVec.ofNat 64 (g.length - i)) := ((c.count).regKeep (by decide)).regKeep (by decide)
  obtain ⟨r62,p63⟩ := one_addi e p62 (by decide) (src := 6) (dst := 6) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs62 (-1) rfl
  let u63 := regStep load.actualEntry 180 u62 6 (BitVec.ofNat 64 (g.length - i) + (-1))
  change At (a := a) load u63 182 at p63
  have counter : HasWord u63 6 (BitVec.ofNat 64 (g.length - (i+1))) := by
    rw [←countStep lt,BitVec.sub_eq_add_neg]
    exact word_set (n := 6) (validReg _ (by decide)) _
  have fromReg : HasWord u63 20 (readPtr a.b a.x.request g (i+1)) := by
    rw [←src]
    exact ((word_set (n := 20) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)
  have toReg : HasWord u63 5 (writePtr a.b node (i+1)) := by
    rw [←dst]
    exact (word_set (n := 5) (validReg _ (by decide)) _).regKeep (by decide)
  obtain ⟨r63,f⟩ := one_branch e p63 (by decide) (lhs := 6) (rhs := 0) (target := 168)
    .ne (-14) _ 0#64 (.inr (validReg _ (by decide))) (.inl rfl) counter rfl rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,countTest room] at r63 f
  have run := r60.append (r61.append (r62.append (r63)))
  simp only [observe,e.width,List.cons_append,List.nil_append] at run
  have path : Runs a (bumpLog a.b) s (if i+1 < g.length then
      jumpStep load.actualEntry 182 u63 (address load.actualEntry 168) else skipStep load.actualEntry 182 u63) := by
    unfold bumpLog;rw [e.entry];exact run
  by_cases take : i+1 < g.length
  · rw [if_pos take] at path f ⊢
    rw [if_pos take] at f
    refine ⟨_,path,⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,?_,?_,?_,⟨?_,?_⟩,?_,?_,?_,c.arena⟩
    · rw [e.entry];exact f.pc
    · exact jump_keeps ((((h.stack).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((((h.out).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((((c.state).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((((c.limit).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((((c.link).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((((c.locals.successor).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps ((((c.locals.stop).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (fromReg) (by decide) (by decide)
    · exact jump_keeps (toReg) (by decide) (by decide)
    · exact jump_keeps (counter) (by decide) (by decide)
  · rw [if_neg take] at path f ⊢
    rw [if_neg take] at f
    refine ⟨_,path,⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,?_,?_,?_,⟨?_,?_⟩,?_,?_,?_,c.arena⟩
    · rw [e.entry];exact f.pc
    · exact skip_keeps ((((h.stack).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((((h.out).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((((c.state).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((((c.limit).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((((c.link).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((((c.locals.successor).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps ((((c.locals.stop).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (fromReg) (by decide) (by decide)
    · exact skip_keeps (toReg) (by decide) (by decide)
    · exact skip_keeps (counter) (by decide) (by decide)

end Quic.SegmentAdd.RISCV64
