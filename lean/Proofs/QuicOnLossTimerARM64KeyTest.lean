import Proofs.QuicOnLossTimerARM64KeyRead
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

variable {v : Address}

def hasHandshakeLog (p : Buffers) : List Event :=
  [⟨p.entry + 364, 4, []⟩,
   ⟨p.entry + 368, 4, []⟩]

theorem hasHandshakeScope (e : Loaded load a) :
    Scoped os.profile a.b (hasHandshakeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 364) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 368) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem hasHandshake (e : Loaded load a) (h : KeyState a 364 v s) :
    ∃ z, Runs a (hasHandshakeLog a.b) s z ∧
      KeyState a (if v &&& 2#64 = 0#64 then 384 else 372) v z := by
  have c := h.sel.ready
  have p := c.here
  let u92 := opf27f013f s
  have r91 := site91 e p
  have p92 : At a u92 368 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r91
  have cond : ConditionHolds .EQ u92.pstate = decide (v &&& 2#64 = 0#64) := by
    change ((((reg s 9) &&& 2#64) == 0)) = _
    rw [h.value]
    apply Bool.eq_iff_iff.mpr
    simp
  have r := site92 e p92
  let dest := a.b.entry + BitVec.ofNat 64 (if v &&& 2#64 = 0#64 then 384 else 372)
  let z := {u92 with pc := dest}
  have jump : op54000080 u92 = z := by
    unfold op54000080 z dest
    rw [cond,p92.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  exact ⟨z,run.append r,⟨⟨⟨⟨rfl,p.live,p.frame⟩,c.sp,c.bank,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,c.view,c.state,c.conn⟩,h.sel.value⟩,h.value⟩

def keysDiscardedLog (p : Buffers) : List Event :=
  [⟨p.entry + 372, 4, []⟩,
   ⟨p.entry + 376, 4, []⟩]

theorem keysDiscardedScope (e : Loaded load a) :
    Scoped os.profile a.b (keysDiscardedLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 372) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 376) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem keysDiscarded (e : Loaded load a) (h : KeyState a 372 v s) :
    ∃ z, Runs a (keysDiscardedLog a.b) s z ∧
      KeyState a (if v &&& 4#64 ≠ 0#64 then 384 else 380) v z := by
  have c := h.sel.ready
  have p := c.here
  let u94 := opf27e013f s
  have r93 := site93 e p
  have p94 : At a u94 376 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r93
  have cond : ConditionHolds .NE u94.pstate = decide (v &&& 4#64 ≠ 0#64) := by
    change (!(((reg s 9) &&& 4#64) == 0)) = _
    rw [h.value]
    apply Bool.eq_iff_iff.mpr
    simp
  have r := site94 e p94
  let dest := a.b.entry + BitVec.ofNat 64 (if v &&& 4#64 ≠ 0#64 then 384 else 380)
  let z := {u94 with pc := dest}
  have jump : op54000041 u94 = z := by
    unfold op54000041 z dest
    rw [cond,p94.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  exact ⟨z,run.append r,⟨⟨⟨⟨rfl,p.live,p.frame⟩,c.sp,c.bank,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,c.view,c.state,c.conn⟩,h.sel.value⟩,h.value⟩


end Quic.OnLossTimer.ARM64
