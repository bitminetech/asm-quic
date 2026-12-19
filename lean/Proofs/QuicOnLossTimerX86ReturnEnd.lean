import Proofs.QuicOnLossTimerX86Return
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

theorem exitScope (e : Loaded load a) :
    Scoped os.profile a.b (exitLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 527 := size os a.b
  refine Scoped.cons (g.observed (d := 512) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 516) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.sp - 48, 8) from .inr (.inr (Geometry.inStack (pushStore e 48 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 518) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.sp - 40, 8) from .inr (.inr (Geometry.inStack (pushStore e 40 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 520) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.sp - 32, 8) from .inr (.inr (Geometry.inStack (pushStore e 32 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 522) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.sp - 24, 8) from .inr (.inr (Geometry.inStack (pushStore e 24 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 524) (w := 1) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.sp - 16, 8) from .inr (.inr (Geometry.inStack (pushStore e 16 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 525) (w := 1) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.sp - 8, 8) from .inr (.inr (Geometry.inStack (pushStore e 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 526) (w := 1) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read, a.b.sp, 8) from .inr (.inr (return_slot e))))) ?_
  exact Scoped.empty

theorem Rearmed.finish (e : Loaded load a) {m : Bytes} {c : Children Cpu}
    (h : Rearmed a s 512 m) :
    ∃ t, Walk a c ((exitLog a.b).map Observation.step) s t ∧ Done 0 a (rearmed a.b m) t := by
  have epi : Epilogue a (rearmed a.b m) s :=
    ⟨h.here.frame,h.view,h.bank,h.here.live,h.ambient,h.sp⟩
  have pos := h.here.pc
  obtain ⟨t,path,done,_⟩ := restore_exit e epi pos h.status
  exact ⟨t,tracked path (exitScope e),done⟩

end Quic.OnLossTimer.X86_64
