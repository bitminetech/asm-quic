import Proofs.QuicCertExtsX86Write

namespace Quic.CertExts.X86_64

open X86
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : Cpu}

theorem frameStore (e : Loaded load a) (d w : Nat)
    (fit : d+w ≤ 1352) (pos : 0 < w) :
    inside (a.b.scratch os.profile) (frameBase a.b + BitVec.ofNat 64 d) w := by
  rw [frame_eq _ os]
  exact e.geometry.frameWord (by rw [show Registered.frame os.profile = 1352 by cases os <;> rfl];exact fit) pos

theorem pushedWord (e : Loaded load a) (d : Nat) (pos : 8 ≤ d) (hi : d ≤ 48) :
    inside (a.b.scratch os.profile) (a.b.sp - BitVec.ofNat 64 d) 8 := by
  have eq : a.b.sp - BitVec.ofNat 64 d = frameBase a.b + BitVec.ofNat 64 (1352-d) := by
    have z : 1352-d+d = 1352 := by omega
    have w := congrArg (BitVec.ofNat 64) z
    rw [BitVec.ofNat_add] at w
    unfold frameBase
    bv_omega
  rw [eq]
  exact frameStore e _ _ (by omega) (by decide)

theorem pushScope (e : Loaded load a) :
    Scoped os.profile a.b (pushLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 0) (w := 1) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.sp-8,8) from .inr (pushedWord e 8 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 1) (w := 1) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.sp-16,8) from .inr (pushedWord e 16 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 2) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.sp-24,8) from .inr (pushedWord e 24 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 4) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.sp-32,8) from .inr (pushedWord e 32 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 6) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.sp-40,8) from .inr (pushedWord e 40 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 8) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.sp-48,8) from .inr (pushedWord e 48 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem writeScope (e : Loaded load a) :
    Scoped os.profile a.b (writeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  obtain ⟨first,second,third,_⟩ := g.outputCells
  refine Scoped.cons (g.observed (d := 872) (w := 3) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.output,8) from .inl first))) ?_
  refine Scoped.cons (g.observed (d := 875) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.output+8,8) from .inl second))) ?_
  refine Scoped.cons (g.observed (d := 879) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.output+16,8) from .inl third))) ?_
  refine Scoped.cons (g.observed (d := 883) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem exitScope (e : Loaded load a) :
    Scoped os.profile a.b (exitLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 903 := size os a.b
  refine Scoped.cons (g.observed (d := 885) (w := 7) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 892) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.sp-48,8) from .inr (.inr (Geometry.inStack (pushedWord e 48 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 894) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.sp-40,8) from .inr (.inr (Geometry.inStack (pushedWord e 40 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 896) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.sp-32,8) from .inr (.inr (Geometry.inStack (pushedWord e 32 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 898) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.sp-24,8) from .inr (.inr (Geometry.inStack (pushedWord e 24 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 900) (w := 1) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.sp-16,8) from .inr (.inr (Geometry.inStack (pushedWord e 16 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 901) (w := 1) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.sp-8,8) from .inr (.inr (Geometry.inStack (pushedWord e 8 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 902) (w := 1) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,a.b.sp,8) from .inr (.inr (return_slot e))))) ?_
  exact Scoped.empty

def finishLog (b : Buffers) := (writeLog b ++ exitLog b).map Observation.step

theorem finishBound (b : Buffers) : cost (finishLog b) ≤ 20 := by
  rw [finishLog,cost_steps]
  change 12 ≤ 20
  decide

theorem finishResult {r : Result} (e : Loaded load a) (c : Answer a s r) :
    ∃ t, Route engine os.profile a.b (children os a.callee) (finishLog a.b) s t ∧
      Done 0 a (original a) t ∧
      BitVec.ofNat 64 (readLE (bytes t.mem) (a.b.output.toNat+0) 8) = flag r ∧
      BitVec.ofNat 64 (readLE (bytes t.mem) (a.b.output.toNat+8) 8) = lo r ∧
      BitVec.ofNat 64 (readLE (bytes t.mem) (a.b.output.toNat+16) 8) = hi r := by
  obtain ⟨u,path,epi,pc,code,mem⟩ := writeResult e c
  obtain ⟨t,exit,done,eq⟩ := restore_exit e epi pc code
  refine ⟨t,.block (path.append exit) ((writeScope e).append (exitScope e)),done,?_⟩
  rw [eq,mem]
  exact deliveredWords e.geometry _ _

end Quic.CertExts.X86_64
