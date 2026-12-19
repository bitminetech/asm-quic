import Proofs.QuicFrameStreamRISCV64Store

noncomputable section
namespace Quic.FrameStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def advanceLog (p : Buffers) : List Event :=
  [⟨p.entry + 124, 4, []⟩,
   ⟨p.entry + 128, 4, []⟩,
   ⟨p.entry + 130, 4, []⟩]

theorem advanceField (e : Loaded load a) {xs : List Address} {k : Address} {i : Nat}
    (q : Reading a xs k i s) (p45 : At (a := a) load s 124)
    (choice : k = 8#64 ∨ k = 4#64 ∨ k = 2#64) :
    ∃ t, Runs a (advanceLog (buffers a)) s t ∧ Reading a xs (k >>> (1 : Nat)) i t ∧
      At (a := a) load t (if k ≠ 2#64 then 50 else 134) := by
  have h := q.fixed
  have c := h.base
  obtain ⟨r45,p46⟩ := one_srli e p45 (by decide) (src := 6) (dst := 6)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ h.mask 1 rfl
  let u46 := regStep load.actualEntry 124 s 6 (k >>> (1 : Nat))
  change At (a := a) load u46 128 at p46
  obtain ⟨r46,p47⟩ := one_addi e p46 (by decide) (src := 0) (dst := 7)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u47 := regStep load.actualEntry 128 u46 7 1
  change At (a := a) load u47 130 at p47
  have lhs : HasWord u47 6 (k >>> (1 : Nat)) := (word_set (n := 6) (validReg _ (by decide)) _).regKeep (by decide)
  have rhs : HasWord u47 7 1#64 := word_set (validReg _ (by decide)) _
  have path := one_branch e p47 (by decide) (lhs := 6) (rhs := 7) (target := 50)
    .ne (-80) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) lhs rhs rfl (pc_relative _ _ rfl) (by decide)
  have test : (k >>> (1 : Nat)) ≠ 1#64 ↔ k ≠ 2#64 := by
    rcases choice with rfl|rfl|rfl <;> decide
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,test] at path
  by_cases b : k ≠ 2#64
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r47,next⟩ := path
    have run := r45.append (r46.append r47)
    refine ⟨_,?_,⟨⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(((c.sp).regKeep (by decide)).regKeep (by decide)).jump⟩,
    h.words,
    (((h.state).regKeep (by decide)).regKeep (by decide)).jump,
    (((h.packet).regKeep (by decide)).regKeep (by decide)).jump,
    (((h.output).regKeep (by decide)).regKeep (by decide)).jump,
    (((h.kind).regKeep (by decide)).regKeep (by decide)).jump,
    (((h.stop).regKeep (by decide)).regKeep (by decide)).jump,
    (((h.src).regKeep (by decide)).regKeep (by decide)).jump,
    (((h.ptr).regKeep (by decide)).regKeep (by decide)).jump,
    lhs.jump,
    h.init.write.write.jump⟩,(((q.cursor).regKeep (by decide)).regKeep (by decide)).jump⟩,next⟩
    simpa only [observe,advanceLog,e.entry,e.width,List.cons_append,List.nil_append] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r47,next⟩ := path
    have run := r45.append (r46.append r47)
    refine ⟨_,?_,⟨⟨⟨c.frame.mem next.frame rfl,c.view,c.spill,(((c.sp).regKeep (by decide)).regKeep (by decide)).skip⟩,
    h.words,
    (((h.state).regKeep (by decide)).regKeep (by decide)).skip,
    (((h.packet).regKeep (by decide)).regKeep (by decide)).skip,
    (((h.output).regKeep (by decide)).regKeep (by decide)).skip,
    (((h.kind).regKeep (by decide)).regKeep (by decide)).skip,
    (((h.stop).regKeep (by decide)).regKeep (by decide)).skip,
    (((h.src).regKeep (by decide)).regKeep (by decide)).skip,
    (((h.ptr).regKeep (by decide)).regKeep (by decide)).skip,
    lhs.skip,
    h.init.write.write.skip⟩,(((q.cursor).regKeep (by decide)).regKeep (by decide)).skip⟩,next⟩
    simpa only [observe,advanceLog,e.entry,e.width,List.cons_append,List.nil_append] using run

end Quic.FrameStream.RISCV64
