import Proofs.QuicOnLossTimerARM64UnackedWalk
import Proofs.QuicOnLossTimerCounter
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

variable {r : SentRing}

def countCheckLog (p : Buffers) : List Event :=
  [⟨p.entry + 468, 4, [(.read, backoffAddr p,8)]⟩,
   ⟨p.entry + 472, 4, []⟩,
   ⟨p.entry + 476, 4, []⟩]

theorem countCheckScope (e : Loaded load a) :
    Scoped os.profile a.b (countCheckLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 468) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, backoffAddr a.b,8) from .inr (.inl g.backoff)))) ?_
  refine Scoped.cons (g.observed (d := 472) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 476) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem countCheck (e : Loaded load a)
    (c : Updated a s 468 (rewound a.b (original a) q r)) :
    ∃ t, Runs a (countCheckLog a.b) s t ∧
      Updated a t (if oldCount a.b (original a) = unset then 484 else 480) (rewound a.b (original a) q r) ∧ reg t 9 = oldCount a.b (original a) + 1 := by
  have g := e.geometry
  have w := c.view.counter g
  have p := c.here
  let u118 := opf9447e69 s
  have r117 := site117 e p (by rw [c.conn];exact p.frame.read e _ _ w.scope)
  have p118 : At a u118 472 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u119 := opb1000529 u118
  have r118 := site118 e p118
  have p119 : At a u119 476 := by
    refine ⟨?_,p118.live,p118.frame⟩
    change u118.pc + 4 = _
    rw [p118.pc,BitVec.add_assoc]
    rfl
  have run := r117.append (r118)
  have raw : reg u118 9 = oldCount a.b (original a) := by
    change s.mem.read64 (reg s 19 + 2296) = _
    rw [c.conn];exact (read_word _ _ w.fit).trans w.value
  have cond : ConditionHolds .CS u119.pstate = decide (oldCount a.b (original a) = unset) := by
    change ConditionHolds .CS (AddWithCarry64 (reg u118 9) 1 false).2 = _
    rw [addCarry,raw]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,show (1 : Address).toNat = 1 by rfl]
    unfold unset;bv_omega
  have r := site119 e p119
  let dest := a.b.entry + BitVec.ofNat 64 (if oldCount a.b (original a) = unset then 484 else 480)
  let z := {u119 with pc := dest}
  have jump : op54000042 u119 = z := by
    unfold op54000042 z dest
    rw [cond,p119.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  have path := run.append r
  simp only [observe,c.conn,List.cons_append,List.nil_append] at path
  refine ⟨z,path,⟨⟨⟨rfl,p.live,p.frame⟩,c.sp,c.bank,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,c.view,c.state,c.conn⟩,?_⟩
  change (AddWithCarry64 (reg u118 9) 1 false).1 = _
  rw [noCarryAdd,raw]

end Quic.OnLossTimer.ARM64
