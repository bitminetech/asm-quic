import Proofs.QuicOnLossTimerARM64Return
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

theorem exitScope (e : Loaded load a) :
    Scoped os.profile a.b (exitLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 516 := size os a.b
  refine Scoped.cons (g.observed (d := 496) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, frameBase a.b + 48, 16) from .inr (.inr (Geometry.inStack (frameStore e 48 16 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 500) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, frameBase a.b + 32, 16) from .inr (.inr (Geometry.inStack (frameStore e 32 16 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 504) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, frameBase a.b + 16, 16) from .inr (.inr (Geometry.inStack (frameStore e 16 16 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 508) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, frameBase a.b + 0, 16) from .inr (.inr (Geometry.inStack (frameStore e 0 16 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 512) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem Rearmed.finish (e : Loaded load a) {m : Bytes} {c : Children State}
    (h : Rearmed a s 496 m) :
    ∃ t, Walk a c ((exitLog a.b).map Observation.step) s t ∧ Done 0 a (rearmed a.b m) t := by
  have epi : Epilogue a (rearmed a.b m) s :=
    ⟨h.here.frame,h.view,h.bank,h.here.live,h.vector,h.reserved,h.x25,h.x26,h.x27,h.x28,h.sp⟩
  have pos := h.here.pc
  obtain ⟨t,path,done,_⟩ := restore_exit e epi pos h.status
  exact ⟨t,tracked path (exitScope e),done⟩

end Quic.OnLossTimer.ARM64
