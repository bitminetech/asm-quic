import Proofs.QuicOnLossTimerX86ProbeScan
import Proofs.QuicOnLossTimerKeyRules
import Proofs.QuicOnLossTimerX86KeysLookup
import Proofs.QuicOnLossTimerX86SelectedLookup
import Proofs.QuicOnLossTimerWords

namespace Quic.OnLossTimer.X86_64

open X86
open Quic.Baseline Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

variable {v : Address}

structure Selection (a : Invocation os) (pc : Nat) (v : Address) (s : Cpu) : Prop where
  ready : Ready a s pc
  value : s.regs.r13 = v

def checkBestLog (p : Buffers) : List Event :=
  [⟨p.entry + 322, 4, []⟩,
   ⟨p.entry + 326, 2, []⟩]

theorem checkBestScope (e : Loaded load a) :
    Scoped os.profile a.b (checkBestLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 322) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 326) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem checkBest (e : Loaded load a) (c : Ready a s 322) (val : s.regs.r13 = v) :
    ∃ z, Runs a (checkBestLog a.b) s z ∧
      Selection a (if v ≠ unset then 387 else 328) v z := by
  have p := c.here
  let u84 := op4983fdff s
  have r83 := site83 e p
  have p84 : At a u84 326 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r83
  simp only [observe,p.pc,List.cons_append,List.nil_append] at run
  have cond : Cc.ne.eval u84.flags = decide (v ≠ unset) := by
    change Cc.ne.eval (Flags.sub .q s.regs.r13 unset s.flags) = _
    rw [different,val]
  have r := site84 e p84
  let dest := a.b.entry + BitVec.ofNat 64 (if v ≠ unset then 387 else 328)
  let z := {u84 with rip := dest}
  have jump : op753b u84 = z := by
    unfold op753b z dest
    rw [cond,p84.pc]
    simp only [decide_eq_true_eq,buffers]
    split
    · have eq : a.b.entry + 326#64 + 2 + 59 = a.b.entry + BitVec.ofNat 64 387 := by bv_omega
      rw [eq,Cpu.setRipChecked,canonicalSite e 387 (by decide)];rfl
    · rw [BitVec.add_assoc];rfl
  rw [jump] at r
  simp only [observe,p84.pc] at r
  exact ⟨z,run.append r,⟨⟨⟨rfl,p.live,p.frame⟩,c.sp,c.bank,c.ambient⟩,c.view,c.state,c.conn⟩,val⟩

def startKeysLog (p : Buffers) : List Event :=
  [⟨p.entry + 328, 6, []⟩]

theorem startKeysScope (e : Loaded load a) :
    Scoped os.profile a.b (startKeysLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 328) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem startKeys (e : Loaded load a) (c : Ready a s 328) :
    ∃ z, Runs a (startKeysLog a.b) s z ∧ Selection a 334 0 z := by
  have p := c.here
  let u86 := op41bd00000000 s
  have r85 := site85 e p
  have p86 : At a u86 334 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 6 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r85
  simp only [observe,p.pc,List.cons_append,List.nil_append] at run
  exact ⟨u86,run,⟨⟨p86,c.sp,c.bank,c.ambient⟩,c.view,c.state,c.conn⟩,rfl⟩

def useHandshakeLog (p : Buffers) : List Event :=
  [⟨p.entry + 381, 6, []⟩]

theorem useHandshakeScope (e : Loaded load a) :
    Scoped os.profile a.b (useHandshakeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 381) (w := 6) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem useHandshake (e : Loaded load a) (c : Ready a s 381) :
    ∃ z, Runs a (useHandshakeLog a.b) s z ∧ Selection a 387 1 z := by
  have p := c.here
  let u99 := op41bd01000000 s
  have r98 := site98 e p
  have p99 : At a u99 387 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 6 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r98
  simp only [observe,p.pc,List.cons_append,List.nil_append] at run
  exact ⟨u99,run,⟨⟨p99,c.sp,c.bank,c.ambient⟩,c.view,c.state,c.conn⟩,rfl⟩

end Quic.OnLossTimer.X86_64
