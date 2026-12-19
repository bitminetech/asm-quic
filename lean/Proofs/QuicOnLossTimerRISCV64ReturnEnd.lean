import Proofs.QuicOnLossTimerRISCV64Return
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

theorem exitScope (e : Loaded load a) :
    Scoped .linuxRV a.b (exitLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 364) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, frameBase a.b + 0,8) from .inr (.inr (Geometry.inStack (frameStore e 0 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 366) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, frameBase a.b + 8,8) from .inr (.inr (Geometry.inStack (frameStore e 8 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 368) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, frameBase a.b + 16,8) from .inr (.inr (Geometry.inStack (frameStore e 16 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 370) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, frameBase a.b + 24,8) from .inr (.inr (Geometry.inStack (frameStore e 24 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 372) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, frameBase a.b + 32,8) from .inr (.inr (Geometry.inStack (frameStore e 32 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 374) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, frameBase a.b + 40,8) from .inr (.inr (Geometry.inStack (frameStore e 40 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 376) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, frameBase a.b + 48,8) from .inr (.inr (Geometry.inStack (frameStore e 48 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 378) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, frameBase a.b + 56,8) from .inr (.inr (Geometry.inStack (frameStore e 56 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 380) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, frameBase a.b + 64,8) from .inr (.inr (Geometry.inStack (frameStore e 64 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 382) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read, frameBase a.b + 72,8) from .inr (.inr (Geometry.inStack (frameStore e 72 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 384) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 386) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem Rearmed.finish (e : Loaded load a) {m : Bytes} {c : Children RAMMachine}
    (h : Rearmed a s 364 m) :
    ∃ t, Walk a c ((exitLog a.b).map Observation.step) s t ∧ Done 0 a (rearmed a.b m) t := by
  have epi : Epilogue a (rearmed a.b m) s :=
    ⟨h.framed,h.view,h.bank,h.sp⟩
  have pos := h.here.pc
  rw [e.caller,← e.entry] at pos
  obtain ⟨t,path,done,_⟩ := restore_exit e epi pos h.status
  exact ⟨t,tracked path (exitScope e),done⟩

end Quic.OnLossTimer.RISCV64
