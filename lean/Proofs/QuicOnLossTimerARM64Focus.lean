import Proofs.QuicOnLossTimerARM64Post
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

def focusLog (p : Buffers) : List Event :=
  [⟨p.entry + 412, 4, []⟩]

theorem focusScope (e : Loaded load a) :
    Scoped os.profile a.b (focusLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 412) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem focus (e : Loaded load a) (c : Ready a s 412)
    (ptr : reg s 0 = spaceBase a.b.connection q)
    (idx : reg s 22 = q.id) :
    ∃ t, Runs a (focusLog a.b) s t ∧ Pending a q 416 (original a) t := by
  have p := c.here
  let u104 := opaa0003f7 s
  have r103 := site103 e p
  have p104 : At a u104 416 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  have run := r103
  exact ⟨u104,run,⟨⟨p104,c.sp,c.bank,c.vector,c.thread,c.fpsr,c.reserved,c.x25,c.x26,c.x27,c.x28⟩,c.view,c.state,c.conn⟩,idx,ptr⟩

end Quic.OnLossTimer.ARM64
