import Proofs.QuicFrameNewCidRISCV64Store

noncomputable section
namespace Quic.FrameNewCid.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameNewCid.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def advanceLog (p : Buffers) : List Event :=
  [⟨p.entry + 110, 4, []⟩,
   ⟨p.entry + 114, 2, []⟩,
   ⟨p.entry + 116, 4, []⟩]

theorem advanceField (e : Loaded load a) {xs : List Address} {k v : Address} {i : Nat}
    (q : Produced a xs k i v s) (p45 : At (a := a) load s 110)
    (choice : k = 16#64 ∨ k = 8#64) :
    ∃ t, Runs a (advanceLog (buffers a)) s t ∧ Produced a xs (k >>> (1 : Nat)) i v t ∧
      At (a := a) load t (if k ≠ 8#64 then 46 else 120) := by
  have h := q.reading.fixed
  have c := h.base
  obtain ⟨r45,p46⟩ := one_srli e p45 (by decide) (src := 6) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.mask 1 rfl
  let u46 := regStep load.actualEntry 110 s 6 (k >>> (1 : Nat))
  change At (a := a) load u46 114 at p46
  obtain ⟨r46,p47⟩ := one_addi e p46 (by decide) (src := 0) (dst := 7)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 4 rfl
  let u47 := regStep load.actualEntry 114 u46 7 4
  change At (a := a) load u47 116 at p47
  have lhs : HasWord u47 6 (k >>> (1 : Nat)) := (word_set (n := 6) (validReg _ (by decide)) _).regKeep (by decide)
  have rhs : HasWord u47 7 4#64 := word_set (validReg _ (by decide)) _
  have path := one_branch e p47 (by decide) (lhs := 6) (rhs := 7) (target := 46)
    .ne (-70) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) lhs rhs rfl (pc_relative _ _ rfl) (by decide)
  have test : (k >>> (1 : Nat)) ≠ 4#64 ↔ k ≠ 8#64 := by
    rcases choice with rfl|rfl <;> decide
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,test] at path
  by_cases b : k ≠ 8#64
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r47,next⟩ := path
    have run := r45.append (r46.append r47)
    refine ⟨_,?_,⟨⟨⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(((c.sp).regKeep (by decide)).regKeep (by decide)).jump⟩,
    h.words,
    (((h.state).regKeep (by decide)).regKeep (by decide)).jump,
    (((h.packet).regKeep (by decide)).regKeep (by decide)).jump,
    (((h.output).regKeep (by decide)).regKeep (by decide)).jump,
    (((h.stop).regKeep (by decide)).regKeep (by decide)).jump,
    (((h.src).regKeep (by decide)).regKeep (by decide)).jump,
    (((h.ptr).regKeep (by decide)).regKeep (by decide)).jump,
    lhs.jump,
    h.init.write.write.jump⟩,(((q.reading.cursor).regKeep (by decide)).regKeep (by decide)).jump⟩,((q.result.regKeep (by decide)).regKeep (by decide)).jump⟩,next⟩
    simpa only [observe,advanceLog,e.entry,e.width,List.cons_append,List.nil_append] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r47,next⟩ := path
    have run := r45.append (r46.append r47)
    refine ⟨_,?_,⟨⟨⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(((c.sp).regKeep (by decide)).regKeep (by decide)).skip⟩,
    h.words,
    (((h.state).regKeep (by decide)).regKeep (by decide)).skip,
    (((h.packet).regKeep (by decide)).regKeep (by decide)).skip,
    (((h.output).regKeep (by decide)).regKeep (by decide)).skip,
    (((h.stop).regKeep (by decide)).regKeep (by decide)).skip,
    (((h.src).regKeep (by decide)).regKeep (by decide)).skip,
    (((h.ptr).regKeep (by decide)).regKeep (by decide)).skip,
    lhs.skip,
    h.init.write.write.skip⟩,(((q.reading.cursor).regKeep (by decide)).regKeep (by decide)).skip⟩,((q.result.regKeep (by decide)).regKeep (by decide)).skip⟩,next⟩
    simpa only [observe,advanceLog,e.entry,e.width,List.cons_append,List.nil_append] using run

end Quic.FrameNewCid.RISCV64
