import Proofs.QuicDerTimeARM64Iteration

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


def advanceLog (b : Buffers) : List Event :=
  [⟨b.entry + 176, 4, []⟩,
   ⟨b.entry + 180, 4, []⟩,
   ⟨b.entry + 184, 4, []⟩,
   ⟨b.entry + 188, 4, []⟩,
   ⟨b.entry + 192, 4, []⟩]

theorem advance {n i : Nat} (e : Loaded load a) (hi : i < 6)
    (prior : Cursor a s n i) (r : Resumed a s t n i) :
    ∃ u, Runs a (advanceLog a.b) t u ∧
      Iteration a u n (i+1) (if i+1 < 6 then 116 else 196) := by
  have c := prior.resume r
  have p44 : At a t 176 := by
    refine ⟨?_,r.live,r.frame⟩
    rw [r.pc]
    cases os <;> rfl
  let u45 := op8b140273 t
  have r44 := site44 e p44
  have p45 : At a u45 180 := by
    refine ⟨?_,p44.live,p44.frame⟩
    change t.pc + 4 = _
    rw [p44.pc,BitVec.add_assoc]
    rfl
  let u46 := opd2800054 u45
  have r45 := site45 e p45
  have p46 : At a u46 184 := by
    refine ⟨?_,p45.live,p45.frame⟩
    change u45.pc + 4 = _
    rw [p45.pc,BitVec.add_assoc]
    rfl
  let u47 := op910022b5 u46
  have r46 := site46 e p46
  have p47 : At a u47 188 := by
    refine ⟨?_,p46.live,p46.frame⟩
    change u46.pc + 4 = _
    rw [p46.pc,BitVec.add_assoc]
    rfl
  let u48 := opeb1602bf u47
  have r47 := site47 e p47
  have p48 : At a u48 192 := by
    refine ⟨?_,p47.live,p47.frame⟩
    change u47.pc + 4 = _
    rw [p47.pc,BitVec.add_assoc]
    rfl
  have r48 := site48 e p48
  let dest := a.b.entry + BitVec.ofNat 64 (if i+1 < 6 then 116 else 196)
  let v := {u48 with pc := dest}
  have cond : ConditionHolds .NE u48.pstate = decide (i+1 < 6) := by
    change ConditionHolds .NE (AddWithCarry64 (reg t 21 + 8) (~~~(reg t 22)) true).2 = _
    rw [different,c.ptr,field_step,c.stop,field_test _ _ _ hi]
  have jump : op54fffda1 u48 = v := by
    unfold op54fffda1 v dest
    rw [cond,p48.pc]
    simp only [decide_eq_true_eq,buffers]
    split <;> rw [BitVec.add_assoc] <;> rfl
  rw [jump] at r48
  refine ⟨v,?_,?_,r.bank,r.parsed,⟨rfl,p48.live,p48.frame⟩,r.stack⟩
  · have path := r44.append (r45.append (r46.append (r47.append (r48))))
    exact path
  · refine ⟨?_,?_,?_,c.stop,c.tag,c.out,c.vector,c.thread,c.fpsr,c.reserved⟩
    · change reg t 19 + reg t 20 = _
      rw [c.pos,c.width,position_step]
    · rw [count_step]; rfl
    · change reg t 21 + 8 = _
      rw [c.ptr,field_step]

end Quic.DerTime.ARM64
