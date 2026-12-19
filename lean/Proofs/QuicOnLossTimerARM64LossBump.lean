import Proofs.QuicOnLossTimerARM64LossTake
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
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

def lossBumpLog (p : Buffers) : List Event :=
  [⟨p.entry + 88, 4, []⟩,
   ⟨p.entry + 92, 4, []⟩,
   ⟨p.entry + 96, 4, []⟩]

theorem lossBumpScope (e : Loaded load a) :
    Scoped os.profile a.b (lossBumpLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 88) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 92) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 96) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem lossBump (e : Loaded load a) (scan : Scan a s 88 i best) :
    ∃ t, Runs a (lossBumpLog a.b) s t ∧ Scan a t (if (i+1).toNat < (3 : Address).toNat then 40 else 100) (i+1) best := by
  have c := scan.ready
  have h := scan.lead
  have p := c.here
  let u23 := op91000694 s
  have r22 := site22 e p
  have p23 : At a u23 92 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u24 := opf1000e9f u23
  have r23 := site23 e p23
  have p24 : At a u24 96 := by
    refine ⟨?_,p23.live,p23.frame⟩
    change u23.pc + 4 = _
    rw [p23.pc,BitVec.add_assoc]
    rfl
  have run := r22.append (r23)
  have cond : ConditionHolds .CC u24.pstate = decide ((i+1).toNat < (3 : Address).toNat) := by
    change ConditionHolds .CC (AddWithCarry64 (reg s 20+1) (~~~3) true).2 = _
    rw [unsignedLT,h.index]
  have r := site24 e p24
  let dest := a.b.entry + BitVec.ofNat 64 (if (i+1).toNat < (3 : Address).toNat then 40 else 100)
  let z := {u24 with pc := dest}
  have jump : op54fffe43 u24 = z := by
    unfold op54fffe43 z dest
    rw [cond,p24.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  refine ⟨z,run.append r,⟨⟨⟨⟨rfl,p.live,p.frame⟩,c.sp,c.bank,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,c.view,c.state,c.conn⟩,?_,h.minimum,h.chosen⟩⟩
  change reg s 20 + 1 = _
  rw [h.index]

end Quic.OnLossTimer.ARM64
