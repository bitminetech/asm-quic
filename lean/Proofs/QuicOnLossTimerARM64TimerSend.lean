import Proofs.QuicOnLossTimerARM64TimerPublic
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

def lossSendTimerLog (p : Buffers) : List Event :=
  [⟨p.entry + 144, 4, []⟩,
   ⟨p.entry + 148, 4, []⟩,
   ⟨p.entry + 152, 4, []⟩]

theorem lossSendTimerScope (e : Loaded load a) :
    Scoped os.profile a.b (lossSendTimerLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 144) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 148) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 152) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem lossSendTimer (e : Loaded load a) {m : Bytes}
    (c : AfterTidy a s 144 m) :
    ∃ t, Runs a (lossSendTimerLog a.b) s t ∧ TimerStart a .loss t ∧ TimerSaved a t ∧
      View a.b (bytes t.mem) m := by
  have p := c.here
  let u37 := opaa1303e0 s
  have r36 := site36 e p
  have p37 : At a u37 148 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u38 := op91034301 u37
  have r37 := site37 e p37
  have p38 : At a u38 152 := by
    refine ⟨?_,p37.live,p37.frame⟩
    change u37.pc + 4 = _
    rw [p37.pc,BitVec.add_assoc]
    rfl
  let t := op97ffff66 u38
  have r38 := site38 e p38
  have run := r36.append (r37.append (r38))
  refine ⟨t,run,⟨p.frame,?_,?_,?_,p.live,c.conn,?_⟩,
    ⟨c.bank,c.vector,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,c.view⟩
  · change u38.pc + (-616) = _
    rw [p38.pc];exact target3 e
  · change u38.pc + 4 = a.b.resume os.profile 3
    rw [p38.pc,resume3,BitVec.add_assoc];rfl
  · rw [Buffers.childSP,show os.profile.stack = 0 by cases os <;> rfl]
    change s.sp = a.b.fp os.profile - 0#64
    rw [BitVec.sub_zero,← frame_eq _ os];exact c.sp
  · exact congrArg (fun w : Address => w + 208) c.state

def probeSendTimerLog (p : Buffers) : List Event :=
  [⟨p.entry + 484, 4, []⟩,
   ⟨p.entry + 488, 4, []⟩,
   ⟨p.entry + 492, 4, []⟩]

theorem probeSendTimerScope (e : Loaded load a) :
    Scoped os.profile a.b (probeSendTimerLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 484) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 488) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 492) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem probeSendTimer (e : Loaded load a) {m : Bytes}
    (c : Updated a s 484 m) :
    ∃ t, Runs a (probeSendTimerLog a.b) s t ∧ TimerStart a .probe t ∧ TimerSaved a t ∧
      View a.b (bytes t.mem) m := by
  have p := c.here
  let u122 := opaa1303e0 s
  have r121 := site121 e p
  have p122 : At a u122 488 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u123 := op91034301 u122
  have r122 := site122 e p122
  have p123 : At a u123 492 := by
    refine ⟨?_,p122.live,p122.frame⟩
    change u122.pc + 4 = _
    rw [p122.pc,BitVec.add_assoc]
    rfl
  let t := op97ffff11 u123
  have r123 := site123 e p123
  have run := r121.append (r122.append (r123))
  refine ⟨t,run,⟨p.frame,?_,?_,?_,p.live,c.conn,?_⟩,
    ⟨c.bank,c.vector,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,c.view⟩
  · change u123.pc + (-956) = _
    rw [p123.pc];exact target9 e
  · change u123.pc + 4 = a.b.resume os.profile 9
    rw [p123.pc,resume9,BitVec.add_assoc];rfl
  · rw [Buffers.childSP,show os.profile.stack = 0 by cases os <;> rfl]
    change s.sp = a.b.fp os.profile - 0#64
    rw [BitVec.sub_zero,← frame_eq _ os];exact c.sp
  · exact congrArg (fun w : Address => w + 208) c.state


end Quic.OnLossTimer.ARM64
