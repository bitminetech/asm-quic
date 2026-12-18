import Proofs.QuicDerTimeDelivery
import Proofs.QuicDerTimeARM64Enter

namespace Quic.DerTime.ARM64

open Arm64
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

structure Answer (a : Invocation os) (s : State) (r : Result) : Prop where
  active : Live a s 544
  valid : reg s 9 = r.valid
  seconds : reg s 0 = r.seconds

def rejectLog (b : Buffers) : List Event :=
  [⟨b.entry + 536,4,[]⟩,
   ⟨b.entry + 540,4,[]⟩]

theorem rejectPath (e : Loaded load a) (h : Live a s 536) :
    ∃ t, Runs a (rejectLog a.b) s t ∧ Answer a t reject := by
  have p := h.atPC
  let u135 := opd2800009 s
  have r134 := site134 e p
  have p135 : At a u135 540 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.pc + 4 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u136 := opd2800000 u135
  have r135 := site135 e p135
  have p136 : At a u136 544 := by
    refine ⟨?_,p135.live,p135.frame⟩
    change u135.pc + 4 = _
    rw [p135.pc,BitVec.add_assoc]
    rfl
  have run := r134.append (r135)
  exact ⟨_,run,⟨⟨p136.pc,p136.live,p136.frame⟩,h.stack,h.bank,h.out,h.vector,h.thread,h.fpsr,h.reserved⟩,rfl,rfl⟩

theorem rejectScope (e : Loaded load a) :
    Scoped os.profile a.b (rejectLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 536) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 540) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.DerTime.ARM64
