import Proofs.QuicDerTimeDelivery
import Proofs.QuicDerTimeX86Enter

namespace Quic.DerTime.X86_64

open X86
open Quic.Baseline Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

structure Answer (a : Invocation os) (s : Cpu) (r : Result) : Prop where
  active : Live a s 527
  valid : s.regs.rcx = r.valid
  seconds : s.regs.rax = r.seconds

def rejectLog (b : Buffers) : List Event :=
  [⟨b.entry + 523,2,[]⟩,
   ⟨b.entry + 525,2,[]⟩]

theorem rejectPath (e : Loaded load a) (h : Live a s 523) :
    ∃ t, Runs a (rejectLog a.b) s t ∧ Answer a t reject := by
  have p := h.atPC
  let u135 := op31c9 s
  have r134 := site134 e p
  have p135 : At a u135 525 := by
    refine ⟨?_,p.live,p.frame⟩
    change s.rip + 2 = _
    rw [p.pc,BitVec.add_assoc]
    rfl
  let u136 := op31c0 u135
  have r135 := site135 e p135
  have p136 : At a u136 527 := by
    refine ⟨?_,p135.live,p135.frame⟩
    change u135.rip + 2 = _
    rw [p135.pc,BitVec.add_assoc]
    rfl
  have run := r134.append (r135)
  simp only [observe,p.pc,p135.pc,List.cons_append,List.nil_append] at run
  exact ⟨_,run,⟨⟨p136.pc,p136.live,p136.frame⟩,h.stack,h.bank,h.ambient⟩,rfl,rfl⟩

theorem rejectScope (e : Loaded load a) :
    Scoped os.profile a.b (rejectLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 523) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 525) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.DerTime.X86_64
