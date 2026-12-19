import Proofs.QuicOnLossTimerX86Deadline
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
variable {f : Space → Address} {pc : Nat} {i : Address} {best : Option Space} {q : Space}


def schedule (a : Invocation os) :=
  SetLossTimer.RFC9002.flightDeadline (timers a.b (original a)).recovery

def spaceOrNone (best : Option Space) := (best.map Space.id).getD unset

structure ProbeLeader (f : Space → Address) (s : Cpu) (i : Address) (best : Option Space) : Prop where
  index : s.regs.rbp = i
  minimum : s.regs.r12 = low f best
  chosen : s.regs.r13 = spaceOrNone best

structure ProbeScan (a : Invocation os) (f : Space → Address) (s : Cpu) (pc : Nat) (i : Address) (best : Option Space) : Prop where
  ready : Ready a s pc
  lead : ProbeLeader f s i best

theorem ProbeLeader.cross (h : ProbeLeader f s i best) (same : Across s t) :
    ProbeLeader f t i best :=
  ⟨same.1.trans h.index,same.2.1.trans h.minimum,same.2.2.1.trans h.chosen⟩

def probeInitLog (p : Buffers) : List Event :=
  [⟨p.entry + 159, 7, []⟩,
   ⟨p.entry + 166, 2, []⟩]

theorem probeInitScope (e : Loaded load a) :
    Scoped os.profile a.b (probeInitLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 159) (w := 7) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 166) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem probeInit (e : Loaded load a) (scan : Scan a s 159 3 none) :
    ∃ t, Runs a (probeInitLog a.b) s t ∧ ProbeScan a f t 168 0 none := by
  have c := scan.ready
  have p := c.here
  let u44 := op49c7c5ffffffff s
  have r43 := site43 e p
  have p44 : At a u44 166 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 7 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u45 := op31ed u44
  have r44 := site44 e p44
  have p45 : At a u45 168 := by
    refine ⟨?_,p44.live,p44.frame⟩
    change u44.rip + 2 = _
    rw [p44.pc,BitVec.add_assoc]
    rfl
  have run := r43.append (r44)
  simp only [observe,p.pc,p44.pc,List.cons_append,List.nil_append] at run
  have min : s.regs.r12 = unset := scan.lead.minimum
  exact ⟨u45,run,⟨⟨p45,c.sp,c.bank,c.ambient⟩,c.view,c.state,c.conn⟩,rfl,min,rfl⟩

end Quic.OnLossTimer.X86_64
