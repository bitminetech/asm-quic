import Proofs.QuicOnLossTimerARM64ProbeScan
import Proofs.QuicOnLossTimerKeyRules
import Proofs.QuicOnLossTimerARM64KeysLookup
import Proofs.QuicOnLossTimerARM64SelectedLookup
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

structure Selection (a : Invocation os) (pc : Nat) (v : Address) (s : State) : Prop where
  ready : Ready a s pc
  value : reg s 22 = v

def checkBestLog (p : Buffers) : List Event :=
  [⟨p.entry + 320, 4, []⟩,
   ⟨p.entry + 324, 4, []⟩]

theorem checkBestScope (e : Loaded load a) :
    Scoped os.profile a.b (checkBestLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 320) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 324) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem checkBest (e : Loaded load a) (c : Ready a s 320) (val : reg s 22 = v) :
    ∃ z, Runs a (checkBestLog a.b) s z ∧
      Selection a (if v ≠ unset then 384 else 328) v z := by
  have p := c.here
  let u81 := opb10006df s
  have r80 := site80 e p
  have p81 : At a u81 324 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r80
  have cond : ConditionHolds .NE u81.pstate = decide (v ≠ unset) := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 22) 1 false).2 = _
    rw [neAfterAdd,val]
  have r := site81 e p81
  let dest := a.b.entry + BitVec.ofNat 64 (if v ≠ unset then 384 else 328)
  let z := {u81 with pc := dest}
  have jump : op540001e1 u81 = z := by
    unfold op540001e1 z dest
    rw [cond,p81.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · rw [BitVec.add_assoc];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  exact ⟨z,run.append r,⟨⟨⟨rfl,p.live,p.frame⟩,c.sp,c.bank,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,c.view,c.state,c.conn⟩,val⟩

def startKeysLog (p : Buffers) : List Event :=
  [⟨p.entry + 328, 4, []⟩]

theorem startKeysScope (e : Loaded load a) :
    Scoped os.profile a.b (startKeysLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 328) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem startKeys (e : Loaded load a) (c : Ready a s 328) :
    ∃ z, Runs a (startKeysLog a.b) s z ∧ Selection a 332 0 z := by
  have p := c.here
  let u83 := opd2800016 s
  have r82 := site82 e p
  have p83 : At a u83 332 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r82
  exact ⟨u83,run,⟨⟨p83,c.sp,c.bank,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,c.view,c.state,c.conn⟩,rfl⟩

def useHandshakeLog (p : Buffers) : List Event :=
  [⟨p.entry + 380, 4, []⟩]

theorem useHandshakeScope (e : Loaded load a) :
    Scoped os.profile a.b (useHandshakeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 380) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem useHandshake (e : Loaded load a) (c : Ready a s 380) :
    ∃ z, Runs a (useHandshakeLog a.b) s z ∧ Selection a 384 1 z := by
  have p := c.here
  let u96 := opd2800036 s
  have r95 := site95 e p
  have p96 : At a u96 384 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r95
  exact ⟨u96,run,⟨⟨p96,c.sp,c.bank,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,c.view,c.state,c.conn⟩,rfl⟩

end Quic.OnLossTimer.ARM64
