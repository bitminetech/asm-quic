import Proofs.QuicCertExtsRISCV64Write

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

theorem frameStore (e : Loaded load a) (d w : Nat)
    (fit : d+w ≤ 1376) (pos : 0 < w) :
    inside (a.b.scratch .linuxRV) (frameBase a.b + BitVec.ofNat 64 d) w := by
  exact e.geometry.frameWord fit pos

theorem pushScope (e : Loaded load a) :
    Scoped .linuxRV a.b (pushLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 0) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 4) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b+0,8) from .inr (frameStore e 0 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 6) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b+8,8) from .inr (frameStore e 8 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 8) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b+16,8) from .inr (frameStore e 16 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 10) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b+24,8) from .inr (frameStore e 24 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 12) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b+32,8) from .inr (frameStore e 32 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 14) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b+40,8) from .inr (frameStore e 40 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 16) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b+48,8) from .inr (frameStore e 48 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 18) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b+56,8) from .inr (frameStore e 56 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 20) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b+64,8) from .inr (frameStore e 64 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 22) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b+72,8) from .inr (frameStore e 72 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 24) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b+80,8) from .inr (frameStore e 80 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 26) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b+88,8) from .inr (frameStore e 88 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 28) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,frameBase a.b+96,8) from .inr (frameStore e 96 8 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem writeScope (e : Loaded load a) :
    Scoped .linuxRV a.b (writeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  obtain ⟨first,second,third,_⟩ := g.outputCells
  refine Scoped.cons (g.observed (d := 568) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,a.b.output,8) from .inl first))) ?_
  refine Scoped.cons (g.observed (d := 572) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,a.b.output+8,8) from .inl second))) ?_
  refine Scoped.cons (g.observed (d := 576) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,a.b.output+16,8) from .inl third))) ?_
  refine Scoped.cons (g.observed (d := 580) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem exitScope (e : Loaded load a) :
    Scoped .linuxRV a.b (exitLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 582) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+0,8) from .inr (.inr (Geometry.inStack (frameStore e 0 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 584) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+8,8) from .inr (.inr (Geometry.inStack (frameStore e 8 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 586) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+16,8) from .inr (.inr (Geometry.inStack (frameStore e 16 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 588) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+24,8) from .inr (.inr (Geometry.inStack (frameStore e 24 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 590) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+32,8) from .inr (.inr (Geometry.inStack (frameStore e 32 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 592) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+40,8) from .inr (.inr (Geometry.inStack (frameStore e 40 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 594) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+48,8) from .inr (.inr (Geometry.inStack (frameStore e 48 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 596) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+56,8) from .inr (.inr (Geometry.inStack (frameStore e 56 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 598) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+64,8) from .inr (.inr (Geometry.inStack (frameStore e 64 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 600) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+72,8) from .inr (.inr (Geometry.inStack (frameStore e 72 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 602) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+80,8) from .inr (.inr (Geometry.inStack (frameStore e 80 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 604) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+88,8) from .inr (.inr (Geometry.inStack (frameStore e 88 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 606) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b+96,8) from .inr (.inr (Geometry.inStack (frameStore e 96 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 608) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 612) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def finishLog (b : Buffers) := (writeLog b ++ exitLog b).map Observation.step

theorem finishBound (b : Buffers) : cost (finishLog b) ≤ 20 := by
  rw [finishLog,cost_steps]
  change 19 ≤ 20
  decide

theorem finishResult {r : Result} (e : Loaded load a) (c : Answer a s r) :
    ∃ t, Route engine .linuxRV a.b (children a.callee) (finishLog a.b) s t ∧
      Done 0 a (original a) t ∧
      BitVec.ofNat 64 (readLE (bytes a t) (a.b.output.toNat+0) 8) = flag r ∧
      BitVec.ofNat 64 (readLE (bytes a t) (a.b.output.toNat+8) 8) = lo r ∧
      BitVec.ofNat 64 (readLE (bytes a t) (a.b.output.toNat+16) 8) = hi r := by
  obtain ⟨u,path,epi,pc,code,mem⟩ := writeResult e c
  obtain ⟨t,exit,done,eq⟩ := restore_exit e epi pc code
  refine ⟨t,.block (path.append exit) ((writeScope e).append (exitScope e)),done,?_⟩
  rw [eq,mem]
  exact deliveredWords e.geometry _ _

end Quic.CertExts.RISCV64
