import Proofs.QuicDerTimeX86Copy

namespace Quic.DerTime.X86_64

open X86
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

variable {n i : Nat}

def widthLog (b : Buffers) : List Event :=
  [⟨b.entry + 109,4,[]⟩,⟨b.entry + 113,2,[]⟩]

theorem width_test (h : count n i = 2 ∨ count n i = 4) :
    decide (BitVec.ofNat 64 (count n i) ≠ 4) = decide (count n i ≠ 4) := by
  rcases h with h|h <;> rw [h] <;> decide

theorem testWidth (e : Loaded load a) (sh : Shape a.input n) (it : Iteration a s n i 109) :
    ∃ t, Runs a (widthLog a.b) s t ∧
      Iteration a t n i (if count n i ≠ 4 then 124 else 115) ∧
      bytes t.mem = bytes s.mem := by
  have p := it.atPC
  let u := op4883fd04 s
  have first := site29 e p
  have m : At a u 113 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have last := site30 e m
  let dest := a.b.entry + BitVec.ofNat 64 (if count n i ≠ 4 then 124 else 115)
  let v := {u with rip := dest}
  have cond : Cc.ne.eval u.flags = decide (count n i ≠ 4) := by
    change Cc.ne.eval (Flags.sub .q s.regs.rbp 4 s.flags) = _
    rw [different,it.cursor.width,width_test (sh.width i)]
  have eq : op7509 u = v := by
    unfold op7509 v dest
    rw [cond,m.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have dst : a.b.entry + 113#64 + 2 + 9 = a.b.entry + BitVec.ofNat 64 124 := by bv_omega
      rw [dst,Cpu.setRipChecked,canonicalSite e 124 (by decide)]
      rfl
    · rw [BitVec.add_assoc];rfl
  rw [eq] at last
  have path := first.append last
  refine ⟨v,?_,⟨?_,it.bank,it.parsed,⟨rfl,p.live,p.frame⟩,it.stack⟩,rfl⟩
  · simp only [observe,p.pc,m.pc,List.cons_append,List.nil_append] at path
    exact path
  · have c := it.cursor
    exact ⟨c.pos,c.width,c.ptr,c.tag,c.ambient⟩

def stageLog (b : Buffers) (n i : Nat) (os : OS) : List Event :=
  copyLog0 b n i os ++ widthLog b ++
  if count n i ≠ 4 then [] else copyLog2 b n i os

theorem copyField (e : Loaded load a) (sh : Shape a.input n) (hi : i < 6)
    (it : Iteration a s n i 101) :
    ∃ t, Runs a (stageLog a.b n i os) s t ∧ Iteration a t n i 124 ∧
      Copied os.profile a.b (piece a.input n i) (piece a.input n i).length (bytes t.mem) := by
  have width := sh.width i
  obtain ⟨u0,r0,h0,c0⟩ := copy0 e sh hi (by omega) it (Copied.nil _ _ _ _)
  obtain ⟨v,br,next,mem⟩ := testWidth e sh h0
  have staged : Copied os.profile a.b (piece a.input n i) 2 (bytes v.mem) := by rw [mem];exact c0
  unfold stageLog
  rw [sh.length hi]
  by_cases short : count n i ≠ 4
  · rw [if_pos short] at next ⊢
    rw [show count n i = 2 by omega]
    exact ⟨v,r0.append br,next,staged⟩
  · rw [if_neg short] at next ⊢
    rw [show count n i = 4 by omega]
    obtain ⟨u2,r2,h2,c2⟩ := copy2 e sh hi (by omega) next staged
    exact ⟨u2,(r0.append br).append r2,h2,c2⟩

end Quic.DerTime.X86_64
