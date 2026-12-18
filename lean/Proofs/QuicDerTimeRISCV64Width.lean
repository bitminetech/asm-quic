import Proofs.QuicDerTimeRISCV64Copy

noncomputable section
namespace Quic.DerTime.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

variable {n i : Nat}

def widthLog (b : Buffers) : List Event :=
  [⟨b.entry + 120,4,[]⟩,⟨b.entry + 122,4,[]⟩]

theorem width_test (h : count n i = 2 ∨ count n i = 4) :
    decide (BitVec.ofNat 64 (count n i) ≠ 4) = decide (count n i ≠ 4) := by
  rcases h with h|h <;> rw [h] <;> decide

theorem testWidth (e : Loaded load a) (sh : Shape a.input n) (it : Iteration a s n i 120) :
    ∃ t, Runs a (widthLog a.b) s t ∧
      Iteration a t n i (if count n i ≠ 4 then 142 else 126) ∧
      bytes a t = bytes a s := by

  have p : At (a := a) load s 120 := ⟨by rw [←e.link.current];exact it.pc,it.frame.1⟩
  obtain ⟨first,m⟩ := one_addi e p (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide)) (by simp [duringCall,volatileReg,ScratchRegister,xreg]) 0 rfl 4 rfl
  let u := regStep load.actualEntry 120 s 5 4
  change At (a := a) load u 122 at m
  have c : Cursor a u n i :=
    ⟨it.cursor.pos.regKeep (by decide),it.cursor.width.regKeep (by decide),
      it.cursor.ptr.regKeep (by decide),it.cursor.stop.regKeep (by decide),
      it.cursor.tag.regKeep (by decide),it.cursor.out.regKeep (by decide)⟩
  have sp : HasWord u 2 (frameBase a.b) := it.stack.regKeep (by decide)
  obtain ⟨last,out⟩ := one_branch e m (by decide) (lhs := 18) (rhs := 5) (target := 142)
    .ne 20 _ 4 (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    c.width (word_set (validReg _ (by decide)) _) rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,width_test (sh.width i),
    decide_eq_true_eq] at last out
  have log := first.append last
  simp only [observe,e.width,List.cons_append,List.nil_append] at log
  by_cases short : count n i ≠ 4
  · simp only [if_pos short] at log out ⊢
    refine ⟨jumpStep load.actualEntry 122 u (address load.actualEntry 142),?_,⟨⟨?_,?_,?_,?_,?_,?_⟩,it.bank,it.parsed,?_,it.frame.mem out.frame rfl,?_⟩,rfl⟩
    · unfold widthLog
      rw [e.link.current]
      exact log
    · exact jump_keeps c.pos (by decide) (by decide)
    · exact jump_keeps c.width (by decide) (by decide)
    · exact jump_keeps c.ptr (by decide) (by decide)
    · exact jump_keeps c.stop (by decide) (by decide)
    · exact jump_keeps c.tag (by decide) (by decide)
    · exact jump_keeps c.out (by decide) (by decide)
    · rw [e.link.current];exact out.pc
    · exact jump_keeps sp (by decide) (by decide)
  · simp only [if_neg short] at log out ⊢
    refine ⟨skipStep load.actualEntry 122 u,?_,⟨⟨?_,?_,?_,?_,?_,?_⟩,it.bank,it.parsed,?_,it.frame.mem out.frame rfl,?_⟩,rfl⟩
    · unfold widthLog
      rw [e.link.current]
      exact log
    · exact skip_keeps c.pos (by decide) (by decide)
    · exact skip_keeps c.width (by decide) (by decide)
    · exact skip_keeps c.ptr (by decide) (by decide)
    · exact skip_keeps c.stop (by decide) (by decide)
    · exact skip_keeps c.tag (by decide) (by decide)
    · exact skip_keeps c.out (by decide) (by decide)
    · rw [e.link.current];exact out.pc
    · exact skip_keeps sp (by decide) (by decide)

def stageLog (b : Buffers) (n i : Nat) : List Event :=
  copyLog0 b n i ++ copyLog1 b n i ++ widthLog b ++
  if count n i ≠ 4 then [] else copyLog2 b n i ++ copyLog3 b n i

theorem copyField (e : Loaded load a) (sh : Shape a.input n) (hi : i < 6)
    (it : Iteration a s n i 104) :
    ∃ t, Runs a (stageLog a.b n i) s t ∧ Iteration a t n i 142 ∧
      Copied .linuxRV a.b (piece a.input n i) (piece a.input n i).length (bytes a t) := by
  have width := sh.width i
  obtain ⟨u0,r0,h0,c0⟩ := copy0 e sh hi (by omega) it (Copied.nil _ _ _ _)
  obtain ⟨u1,r1,h1,c1⟩ := copy1 e sh hi (by omega) h0 c0
  obtain ⟨v,br,next,mem⟩ := testWidth e sh h1
  have staged : Copied .linuxRV a.b (piece a.input n i) 2 (bytes a v) := by rw [mem];exact c1
  unfold stageLog
  rw [sh.length hi]
  by_cases short : count n i ≠ 4
  · rw [if_pos short] at next ⊢
    rw [show count n i = 2 by omega]
    exact ⟨v,(r0.append r1).append br,next,staged⟩
  · rw [if_neg short] at next ⊢
    rw [show count n i = 4 by omega]
    obtain ⟨u2,r2,h2,c2⟩ := copy2 e sh hi (by omega) next staged
    obtain ⟨u3,r3,h3,c3⟩ := copy3 e sh hi (by omega) h2 c2
    exact ⟨u3,((r0.append r1).append br).append (r2.append r3),h3,c3⟩

end Quic.DerTime.RISCV64
