import Proofs.QuicOnLossTimerARM64LossScan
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


theorem noCarryAdd (a b : Address) : (AddWithCarry64 a b false).1 = a + b := by
  change (0#65 + (b.setWidth 65 + a.setWidth 65)).setWidth 64 = _
  bv_omega

theorem cmnZero (a : Address) : ConditionHolds .EQ (AddWithCarry64 a 1 false).2 =
    decide (a = unset) := by
  change ((AddWithCarry64 a 1 false).1 == 0#64) = _
  rw [noCarryAdd]
  apply Bool.eq_iff_iff.mpr
  simp only [beq_iff_eq, decide_eq_true_eq]
  unfold unset
  bv_omega

def lossDecideLog (p : Buffers) : List Event :=
  [⟨p.entry + 100, 4, []⟩,
   ⟨p.entry + 104, 4, []⟩]

theorem lossDecideScope (e : Loaded load a) :
    Scoped os.profile a.b (lossDecideLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 100) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 104) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem lossDecide (e : Loaded load a) (eqBest : best = earliest (times a)) (scan : Scan a s 100 3 (best)) :
    ∃ t, Runs a (lossDecideLog a.b) s t ∧
      Scan a t (if best = none then 160 else 108) 3 (best) := by
  have c := scan.ready
  have h := scan.lead
  have iff_none : low (times a) (best) = unset ↔ best = none := by
    rw [eqBest]
    cases eq : earliest (times a) with
    | none => simp [low]
    | some q => simp [low,(selected _ _ eq).1]
  have p := c.here
  let u26 := opb10006bf s
  have r25 := site25 e p
  have p26 : At a u26 104 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r25
  have cond : ConditionHolds .EQ u26.pstate = decide (best = none) := by
    change ConditionHolds .EQ (AddWithCarry64 (reg s 21) 1 false).2 = _
    rw [cmnZero,h.minimum]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,iff_none]
  have r := site26 e p26
  let dest := a.b.entry + BitVec.ofNat 64 (if best = none then 160 else 108)
  let z := {u26 with pc := dest}
  have jump : op540001c0 u26 = z := by
    unfold op540001c0 z dest
    rw [cond,p26.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  exact ⟨z,run.append r,⟨⟨⟨⟨rfl,p.live,p.frame⟩,c.sp,c.bank,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,c.view,c.state,c.conn⟩,h.index,h.minimum,h.chosen⟩⟩

variable {c : Children State} {pack : SpaceLog → c.Log}

def startLog (pack : SpaceLog → c.Log) (a : Invocation os) :=
  ((pushLog a.b ++ beginLog a.b).map Observation.step ++ lossScanLog (c := c) pack a) ++
    (lossDecideLog a.b).map Observation.step

theorem chooseBranch (e : Loaded load a) (env : SpaceEnv a) (links : SupportsSpace a c pack)
    (input : readLE (original a) a.b.request.toNat 8 = a.b.conn) :
    ∃ t, Walk a c (startLog (c := c) pack a) a.initial t ∧
      Scan a t (if earliest (times a) = none then 160 else 108) 3 (earliest (times a)) := by
  obtain ⟨u,init,permits,started⟩ := enter e input
  obtain ⟨v,loop,checked⟩ := lossScan e env links started
  obtain ⟨w,go,final⟩ := lossDecide e rfl checked
  exact ⟨w,((tracked init permits).append loop).append (tracked go (lossDecideScope e)),final⟩

end Quic.OnLossTimer.ARM64
