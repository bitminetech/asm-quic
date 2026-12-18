import Proofs.QuicCertExtsARM64Write

namespace Quic.CertExts.ARM64

open Arm64
open Quic.Baseline Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

theorem frameStore (e : Loaded load a) (d w : Nat)
    (fit : d+w ≤ 1360) (pos : 0 < w) :
    inside (a.b.scratch os.profile) (frameBase a.b + BitVec.ofNat 64 d) w := by
  rw [frame_eq _ os]
  exact e.geometry.frameWord (by rw [show Registered.frame os.profile = 1360 by cases os <;> rfl];exact fit) pos


theorem saveStore (e : Loaded load a) (d w : Nat) (fit : d+w ≤ 96) (pos : 0 < w) :
    inside (a.b.scratch os.profile) (saveBase a.b + BitVec.ofNat 64 d) w := by
  have ok := frameStore e (1264+d) w (by omega) pos
  rw [BitVec.ofNat_add,←BitVec.add_assoc] at ok
  exact ok

theorem pushScope (e : Loaded load a) :
    Scoped os.profile a.b (pushLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 0) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,saveBase a.b+0,16) from .inr (saveStore e 0 16 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 4) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 8) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,saveBase a.b+16,16) from .inr (saveStore e 16 16 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 12) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,saveBase a.b+32,16) from .inr (saveStore e 32 16 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 16) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,saveBase a.b+48,16) from .inr (saveStore e 48 16 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 20) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,saveBase a.b+64,16) from .inr (saveStore e 64 16 (by decide) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 24) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,saveBase a.b+80,16) from .inr (saveStore e 80 16 (by decide) (by decide))))) ?_
  exact Scoped.empty

theorem writeScope (e : Loaded load a) :
    Scoped os.profile a.b (writeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  obtain ⟨first,second,third,_⟩ := g.outputCells
  have whole : inside a.b.answer a.b.output 16 := by simp [inside,Buffers.answer]
  refine Scoped.cons (g.observed (d := 740) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.output,16) from .inl whole))) ?_
  refine Scoped.cons (g.observed (d := 744) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.output+16,8) from .inl third))) ?_
  refine Scoped.cons (g.observed (d := 748) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 752) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem exitScope (e : Loaded load a) :
    Scoped os.profile a.b (exitLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 784 := size os a.b
  refine Scoped.cons (g.observed (d := 756) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,saveBase a.b+80,16) from .inr (.inr (Geometry.inStack (saveStore e 80 16 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 760) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,saveBase a.b+64,16) from .inr (.inr (Geometry.inStack (saveStore e 64 16 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 764) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,saveBase a.b+48,16) from .inr (.inr (Geometry.inStack (saveStore e 48 16 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 768) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,saveBase a.b+32,16) from .inr (.inr (Geometry.inStack (saveStore e 32 16 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 772) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,saveBase a.b+16,16) from .inr (.inr (Geometry.inStack (saveStore e 16 16 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 776) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,saveBase a.b+0,16) from .inr (.inr (Geometry.inStack (saveStore e 0 16 (by decide) (by decide))))))) ?_
  refine Scoped.cons (g.observed (d := 780) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def finishLog (b : Buffers) := (writeLog b ++ exitLog b).map Observation.step

theorem finishBound (b : Buffers) : cost (finishLog b) ≤ 20 := by
  rw [finishLog,cost_steps]
  change 11 ≤ 20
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

end Quic.CertExts.ARM64
