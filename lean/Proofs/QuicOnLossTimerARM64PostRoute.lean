import Proofs.QuicOnLossTimerARM64Flag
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

def appProbeLog (p : Buffers) : List Event :=
  [⟨p.entry + 428, 4, []⟩,
   ⟨p.entry + 432, 4, []⟩]

theorem appProbeScope (e : Loaded load a) :
    Scoped os.profile a.b (appProbeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 428) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 432) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem appProbe {m : Bytes} (e : Loaded load a) (h : Pending a q 428 m s) :
    ∃ t, Runs a (appProbeLog a.b) s t ∧
      Pending a q (if q = .application then 468 else 436) m t := by
  have c := h.current
  simp only [← id_application q]
  have p := c.here
  let u108 := opf1000adf s
  have r107 := site107 e p
  have p108 : At a u108 432 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r107
  have cond : ConditionHolds .EQ u108.pstate = decide (q.id = 2) := by
    change ConditionHolds .EQ (AddWithCarry64 (reg s 22) (~~~2) true).2 = _
    rw [equalWords,h.index]
  have r := site108 e p108
  let dest := a.b.entry + BitVec.ofNat 64 (if q.id = 2 then 468 else 436)
  let z := {u108 with pc := dest}
  have jump : op54000120 u108 = z := by
    unfold op54000120 z dest
    rw [cond,p108.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  exact ⟨z,run.append r,⟨⟨⟨rfl,p.live,p.frame⟩,c.sp,c.bank,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,c.view,c.state,c.conn⟩,h.index,h.saved⟩

def postLog (p : Buffers) (q : Space) :=
  (focusLog p ++ setFlagLog p q) ++ appProbeLog p

theorem post (e : Loaded load a) (c : Ready a s 412)
    (ptr : reg s 0 = spaceBase a.b.connection q)
    (idx : reg s 22 = q.id) :
    ∃ t, Runs a (postLog a.b q) s t ∧ Scoped os.profile a.b (postLog a.b q) ∧
      Pending a q (if q = .application then 468 else 436) (posted a.b (original a) q) t := by
  obtain ⟨u,look,atSpace⟩ := focus (q := q) e c ptr idx
  obtain ⟨v,store,flag⟩ := setFlag e atSpace
  obtain ⟨t,run,pending⟩ := appProbe e flag
  exact ⟨t,(look.append store).append run,
    ((focusScope e).append (setFlagScope e q)).append (appProbeScope e),pending⟩

end Quic.OnLossTimer.ARM64
