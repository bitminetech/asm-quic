import Proofs.QuicDerTimeARM64Copy

namespace Quic.DerTime.ARM64

open Arm64
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

variable {n i : Nat}

def widthLog (b : Buffers) : List Event :=
  [⟨b.entry + 132,4,[]⟩,⟨b.entry + 136,4,[]⟩]

theorem width_test (h : count n i = 2 ∨ count n i = 4) :
    decide (BitVec.ofNat 64 (count n i) ≠ 4) = decide (count n i ≠ 4) := by
  rcases h with h|h <;> rw [h] <;> decide

theorem testWidth (e : Loaded load a) (sh : Shape a.input n) (it : Iteration a s n i 132) :
    ∃ t, Runs a (widthLog a.b) s t ∧
      Iteration a t n i (if count n i ≠ 4 then 156 else 140) ∧
      bytes t.mem = bytes s.mem := by
  have p := it.atPC
  let u := opf100129f s
  have first := site33 e p
  have m : At a u 136 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have last := site34 e m
  let dest := a.b.entry + BitVec.ofNat 64 (if count n i ≠ 4 then 156 else 140)
  let v := {u with pc := dest}
  have cond : ConditionHolds .NE u.pstate = decide (count n i ≠ 4) := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 20) (~~~(4 : Address)) true).2 = _
    rw [different,it.cursor.width,width_test (sh.width i)]
  have eq : op540000a1 u = v := by
    unfold op540000a1 v dest
    rw [cond,m.pc]
    simp only [decide_eq_true_eq,buffers]
    split <;> rw [BitVec.add_assoc] <;> rfl
  rw [eq] at last
  have path := first.append last
  refine ⟨v,?_,⟨?_,it.bank,it.parsed,⟨rfl,p.live,p.frame⟩,it.stack⟩,rfl⟩
  · exact path
  · have c := it.cursor
    exact ⟨c.pos,c.width,c.ptr,c.stop,c.tag,c.out,c.vector,c.thread,c.fpsr,c.reserved⟩

def stageLog (b : Buffers) (n i : Nat) (os : OS) : List Event :=
  copyLog0 b n i os ++ copyLog1 b n i os ++ widthLog b ++
  if count n i ≠ 4 then [] else copyLog2 b n i os ++ copyLog3 b n i os

theorem copyField (e : Loaded load a) (sh : Shape a.input n) (hi : i < 6)
    (it : Iteration a s n i 116) :
    ∃ t, Runs a (stageLog a.b n i os) s t ∧ Iteration a t n i 156 ∧
      Copied os.profile a.b (piece a.input n i) (piece a.input n i).length (bytes t.mem) := by
  have width := sh.width i
  obtain ⟨u0,r0,h0,c0⟩ := copy0 e sh hi (by omega) it (Copied.nil _ _ _ _)
  obtain ⟨u1,r1,h1,c1⟩ := copy1 e sh hi (by omega) h0 c0
  obtain ⟨v,br,next,mem⟩ := testWidth e sh h1
  have staged : Copied os.profile a.b (piece a.input n i) 2 (bytes v.mem) := by rw [mem];exact c1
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

end Quic.DerTime.ARM64
