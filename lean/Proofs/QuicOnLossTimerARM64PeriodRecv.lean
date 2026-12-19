import Proofs.QuicOnLossTimerARM64PeriodSend
import Proofs.QuicOnLossTimerARM64Compare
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

variable {x : Address}

structure ReturnedPeriod (a : Invocation os) (w : Address) (s t : State) : Prop where
  ready : Ready a t 268
  keeps : Across s t
  value : reg t 0 = w

def periodOKLog (p : Buffers) : List Event :=
  [⟨p.entry + 252, 4, []⟩,
   ⟨p.entry + 256, 4, [(.read, frameBase p + 104,8)]⟩,
   ⟨p.entry + 260, 4, []⟩]

theorem periodOKScope (e : Loaded load a) :
    Scoped os.profile a.b (periodOKLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 252) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 256) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, frameBase a.b + 104,8) from .inr (.inr (Geometry.inStack (frameStore e 104 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 260) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem periodOK {u : State} {w : Address} (e : Loaded load a)
    (h : PeriodBack a x u s) (res : periodResult a x = (0,some w)) :
    ∃ t, Runs a (periodOKLog a.b) s t ∧ ReturnedPeriod a w u t := by
  have c := h.ready
  have p := c.here
  have status := h.status
  rw [res] at status
  have out := e.geometry.workNext
  have data : s.mem.read64 (s.sp+104) = w := by
    rw [c.sp,← nextAddr os,read_word _ _ out.fit,h.result w (by rw [res])]
  change reg s 0 = 0 at status
  have r0 := site63 e p
  let b := {s with pc := s.pc + 4}
  have jump : opb5000060 s = b := by unfold opb5000060;rw [status];rfl
  rw [jump] at r0
  have p0 : At a b 256 := by
    refine ⟨?_,p.live,p.frame⟩
    unfold b;dsimp only;rw [p.pc,BitVec.add_assoc];rfl

  have r1 := site64 e p0 (aligned_sp e c.sp) (by
    change s.mem.canRead (s.sp+104) 8 = true
    rw [c.sp,← nextAddr os]
    exact p.frame.read e _ _ (.inr (.inr out.read)))
  let u1 := opf94037e0 b
  have p1 : At a u1 260 := by
    refine ⟨?_,p.live,p.frame⟩
    change b.pc + 4 = _
    rw [p0.pc,BitVec.add_assoc];rfl
  have r2 := site65 e p1
  let t := op14000002 u1
  have run := r0.append (r1.append r2)
  have sp : b.sp = frameBase a.b := c.sp
  simp only [observe,sp,List.cons_append,List.nil_append] at run
  have fin : At a t 268 := by
    refine ⟨?_,p.live,p.frame⟩
    change u1.pc + 8 = _
    rw [p1.pc,BitVec.add_assoc];rfl
  exact ⟨t,run,⟨⟨fin,c.sp,c.bank,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,c.view,c.state,c.conn⟩,h.keeps,data⟩

def periodOverflowLog (p : Buffers) : List Event :=
  [⟨p.entry + 252, 4, []⟩,
   ⟨p.entry + 264, 4, []⟩]

theorem periodOverflowScope (e : Loaded load a) :
    Scoped os.profile a.b (periodOverflowLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 252) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 264) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem periodOverflow {u : State} (e : Loaded load a)
    (h : PeriodBack a x u s) (res : periodResult a x = (2,none)) :
    ∃ t, Runs a (periodOverflowLog a.b) s t ∧ ReturnedPeriod a unset u t := by
  have c := h.ready
  have p := c.here
  have status := h.status
  rw [res] at status
  change reg s 0 = 2 at status
  have r0 := site63 e p
  let b := {s with pc := s.pc + 12}
  have jump : opb5000060 s = b := by unfold opb5000060;rw [status];rfl
  rw [jump] at r0
  have p0 : At a b 264 := by
    refine ⟨?_,p.live,p.frame⟩
    unfold b;dsimp only;rw [p.pc,BitVec.add_assoc];rfl

  have r1 := site66 e p0
  let t := op92800000 b
  have run := r0.append r1
  have fin : At a t 268 := by
    refine ⟨?_,p.live,p.frame⟩
    change b.pc + 4 = _
    rw [p0.pc,BitVec.add_assoc];rfl
  exact ⟨t,run,⟨⟨fin,c.sp,c.bank,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,c.view,c.state,c.conn⟩,h.keeps,rfl⟩


end Quic.OnLossTimer.ARM64
