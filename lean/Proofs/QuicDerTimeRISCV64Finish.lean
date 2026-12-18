import Proofs.QuicDerTimeRISCV64Write

noncomputable section
namespace Quic.DerTime.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem writeScope (e : Loaded load a) :
    Scoped .linuxRV a.b (writeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 444) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,a.b.output,8) from .inl g.outputCells.1))) ?_
  refine Scoped.cons (g.observed (d := 448) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,a.b.output+8,8) from .inl g.outputCells.2.1))) ?_
  refine Scoped.cons (g.observed (d := 452) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem exitScope (e : Loaded load a) :
    Scoped .linuxRV a.b (exitLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 454) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+0,8) from .inr (.inr (Geometry.inStack (frameStore e 0 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 456) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+8,8) from .inr (.inr (Geometry.inStack (frameStore e 8 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 458) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+16,8) from .inr (.inr (Geometry.inStack (frameStore e 16 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 460) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+24,8) from .inr (.inr (Geometry.inStack (frameStore e 24 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 462) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+32,8) from .inr (.inr (Geometry.inStack (frameStore e 32 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 464) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+40,8) from .inr (.inr (Geometry.inStack (frameStore e 40 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 466) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+48,8) from .inr (.inr (Geometry.inStack (frameStore e 48 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 468) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+56,8) from .inr (.inr (Geometry.inStack (frameStore e 56 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 470) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+64,8) from .inr (.inr (Geometry.inStack (frameStore e 64 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 472) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+72,8) from .inr (.inr (Geometry.inStack (frameStore e 72 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 474) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+80,8) from .inr (.inr (Geometry.inStack (frameStore e 80 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 476) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+88,8) from .inr (.inr (Geometry.inStack (frameStore e 88 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 478) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+96,8) from .inr (.inr (Geometry.inStack (frameStore e 96 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 480) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 482) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def finishLog (b : Buffers) := (writeLog b ++ exitLog b).map Observation.step

theorem finishBound (b : Buffers) : cost (finishLog b) ≤ 18 := by
  rw [finishLog,cost_steps]
  change 18 ≤ 18
  decide

theorem finishResult {r : Result} (e : Loaded load a) (c : Answer a s r) :
    ∃ t, Route engine .linuxRV a.b (children a.callee) (finishLog a.b) s t ∧
      Done 0 a (original a) t ∧
      BitVec.ofNat 64 (readLE (bytes a t) (a.b.output.toNat+0) 8) = r.valid ∧
      BitVec.ofNat 64 (readLE (bytes a t) (a.b.output.toNat+8) 8) = r.seconds := by
  obtain ⟨u,path,epi,pc,code,mem⟩ := writeResult e c
  obtain ⟨t,exit,done,eq⟩ := restore_exit e epi pc code
  refine ⟨t,.block (path.append exit) ((writeScope e).append (exitScope e)),done,?_⟩
  rw [eq,mem]
  exact deliveredWords e.geometry _ _

end Quic.DerTime.RISCV64
