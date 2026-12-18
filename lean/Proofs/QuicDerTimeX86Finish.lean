import Proofs.QuicDerTimeX86Write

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

theorem writeScope (e : Loaded load a) :
    Scoped os.profile a.b (writeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 527) (w := 5) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,frameBase a.b+64,8) from .inr (.inr (Geometry.inStack (frameStore e 64 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 532) (w := 3) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.output,8) from .inl g.outputCells.1))) ?_
  refine Scoped.cons (g.observed (d := 535) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.output+8,8) from .inl g.outputCells.2.1))) ?_
  refine Scoped.cons (g.observed (d := 539) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem exitScope (e : Loaded load a) :
    Scoped os.profile a.b (exitLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 556 := size os a.b
  refine Scoped.cons (g.observed (d := 541) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 545) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.sp - 48,8) from .inr (.inr (Geometry.inStack (pushedWord e 48 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 547) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.sp - 40,8) from .inr (.inr (Geometry.inStack (pushedWord e 40 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 549) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.sp - 32,8) from .inr (.inr (Geometry.inStack (pushedWord e 32 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 551) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.sp - 24,8) from .inr (.inr (Geometry.inStack (pushedWord e 24 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 553) (w := 1) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.sp - 16,8) from .inr (.inr (Geometry.inStack (pushedWord e 16 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 554) (w := 1) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.sp - 8,8) from .inr (.inr (Geometry.inStack (pushedWord e 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 555) (w := 1) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.sp,8) from .inr (.inr (return_slot e))))) ?_
  exact Scoped.empty

def finishLog (b : Buffers) := (writeLog b ++ exitLog b).map Observation.step

theorem finishBound (b : Buffers) : cost (finishLog b) ≤ 18 := by
  rw [finishLog,cost_steps]
  change 12 ≤ 18
  decide

theorem finishResult {r : Result} (e : Loaded load a) (c : Answer a s r) :
    ∃ t, Route engine os.profile a.b (children os a.callee) (finishLog a.b) s t ∧
      Done 0 a (original a) t ∧
      BitVec.ofNat 64 (readLE (bytes t.mem) (a.b.output.toNat+0) 8) = r.valid ∧
      BitVec.ofNat 64 (readLE (bytes t.mem) (a.b.output.toNat+8) 8) = r.seconds := by
  obtain ⟨u,path,epi,pc,code,mem⟩ := writeResult e c
  obtain ⟨t,exit,done,eq⟩ := restore_exit e epi pc code
  refine ⟨t,.block (path.append exit) ((writeScope e).append (exitScope e)),done,?_⟩
  rw [eq,mem]
  exact deliveredWords e.geometry _ _

end Quic.DerTime.X86_64
