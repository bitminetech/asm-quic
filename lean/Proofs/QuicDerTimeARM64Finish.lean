import Proofs.QuicDerTimeARM64Write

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

theorem writeScope (e : Loaded load a) :
    Scoped os.profile a.b (writeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  have whole : inside a.b.answer a.b.output 16 := by
    unfold inside Buffers.answer
    simp
  refine Scoped.cons (g.observed (d := 544) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.output,16) from .inl whole))) ?_
  refine Scoped.cons (g.observed (d := 548) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem exitScope (e : Loaded load a) :
    Scoped os.profile a.b (exitLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 552) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,frameBase a.b+80,16) from .inr (.inr (Geometry.inStack (frameStore e 80 16 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 556) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,frameBase a.b+64,16) from .inr (.inr (Geometry.inStack (frameStore e 64 16 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 560) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,frameBase a.b+48,16) from .inr (.inr (Geometry.inStack (frameStore e 48 16 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 564) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,frameBase a.b+32,16) from .inr (.inr (Geometry.inStack (frameStore e 32 16 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 568) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,frameBase a.b+16,16) from .inr (.inr (Geometry.inStack (frameStore e 16 16 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 572) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,frameBase a.b+0,16) from .inr (.inr (Geometry.inStack (frameStore e 0 16 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 576) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def finishLog (b : Buffers) := (writeLog b ++ exitLog b).map Observation.step

theorem finishBound (b : Buffers) : cost (finishLog b) ≤ 18 := by
  rw [finishLog,cost_steps]
  change 9 ≤ 18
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

end Quic.DerTime.ARM64
