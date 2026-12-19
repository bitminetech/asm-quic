import Proofs.QuicOnLossTimerARM64ProbeTake
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.ARM64

open Arm64
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.SetLossTimer (Space spaceBase unset)
variable {f : Space → Address} {pc : Nat} {i : Address} {best : Option Space} {q : Space}

def probeBumpLog (p : Buffers) : List Event :=
  [⟨p.entry + 308, 4, []⟩,
   ⟨p.entry + 312, 4, []⟩,
   ⟨p.entry + 316, 4, []⟩]

theorem probeBumpScope (e : Loaded load a) :
    Scoped os.profile a.b (probeBumpLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 308) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 312) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 316) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem probeBump (e : Loaded load a) (scan : ProbeScan a f s 308 i best) :
    ∃ t, Runs a (probeBumpLog a.b) s t ∧ ProbeScan a f t (if (i+1).toNat < (3 : Address).toNat then 168 else 320) (i+1) best := by
  have c := scan.ready
  have h := scan.lead
  have p := c.here
  let u78 := op91000694 s
  have r77 := site77 e p
  have p78 : At a u78 312 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u79 := opf1000e9f u78
  have r78 := site78 e p78
  have p79 : At a u79 316 := by
    refine ⟨?_,p78.live,p78.frame⟩
    change u78.pc + 4 = _
    rw [p78.pc,BitVec.add_assoc]
    rfl
  have run := r77.append (r78)
  have cond : ConditionHolds .CC u79.pstate = decide ((i+1).toNat < (3 : Address).toNat) := by
    change ConditionHolds .CC (AddWithCarry64 (reg s 20+1) (~~~3) true).2 = _
    rw [unsignedLT,h.index]
  have r := site79 e p79
  let dest := a.b.entry + BitVec.ofNat 64 (if (i+1).toNat < (3 : Address).toNat then 168 else 320)
  let z := {u79 with pc := dest}
  have jump : op54fffb63 u79 = z := by
    unfold op54fffb63 z dest
    rw [cond,p79.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  refine ⟨z,run.append r,⟨⟨⟨⟨rfl,p.live,p.frame⟩,c.sp,c.bank,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,c.view,c.state,c.conn⟩,?_,h.minimum,h.chosen⟩⟩
  change reg s 20 + 1 = _
  rw [h.index]

end Quic.OnLossTimer.ARM64
