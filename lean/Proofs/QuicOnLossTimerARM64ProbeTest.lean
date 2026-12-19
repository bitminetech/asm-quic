import Proofs.QuicOnLossTimerARM64ProbeInit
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

def probeTestLog (p : Buffers) : List Event :=
  [⟨p.entry + 292, 4, []⟩,
   ⟨p.entry + 296, 4, []⟩]

theorem probeTestScope (e : Loaded load a) :
    Scoped os.profile a.b (probeTestLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 292) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 296) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem probeTest (e : Loaded load a)
    (c : Ready a s 292) (h : ProbeLeader f s q.id best)
    (val : reg s 9 = f q) :
    ∃ z, Runs a (probeTestLog a.b) s z ∧
      ProbeScan a f z (if (low f best).toNat ≤ (f q).toNat then 308 else 300) q.id best ∧
      reg z 9 = f q := by
  have p := c.here
  let u74 := opeb15013f s
  have r73 := site73 e p
  have p74 : At a u74 296 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r73
  have cond : ConditionHolds .CS u74.pstate = decide ((low f best).toNat ≤ (f q).toNat) := by
    change ConditionHolds .CS (AddWithCarry64 (reg s 9) (~~~(reg s 21)) true).2 = _
    rw [unsignedGE,val,h.minimum]
  have r := site74 e p74
  let dest := a.b.entry + BitVec.ofNat 64 (if (low f best).toNat ≤ (f q).toNat then 308 else 300)
  let z := {u74 with pc := dest}
  have jump : op54000062 u74 = z := by
    unfold op54000062 z dest
    rw [cond,p74.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  exact ⟨z,run.append r,⟨⟨⟨⟨rfl,p.live,p.frame⟩,c.sp,c.bank,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,c.view,c.state,c.conn⟩,h.index,h.minimum,h.chosen⟩,val⟩

end Quic.OnLossTimer.ARM64
