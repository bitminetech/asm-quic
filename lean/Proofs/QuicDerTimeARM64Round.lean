import Proofs.QuicDerTimeARM64Issue
import Proofs.QuicDerTimeScope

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

variable {n i : Nat}

theorem copyScope0 (e : Loaded load a) (sh : Shape a.input n) (hi : i < 6) (fit : 0+1 ≤ count n i) :
    Scoped os.profile a.b (copyLog0 a.b n i os) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 116) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,fromField a.b n i 0,1) from .inr (.inl (e.source.fieldInside g sh hi fit (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 120) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,toStage os.profile a.b 0,1) from .inr (g.copyArea (by decide))))) ?_
  exact Scoped.empty

theorem copyScope1 (e : Loaded load a) (sh : Shape a.input n) (hi : i < 6) (fit : 1+1 ≤ count n i) :
    Scoped os.profile a.b (copyLog1 a.b n i os) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 124) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,fromField a.b n i 1,1) from .inr (.inl (e.source.fieldInside g sh hi fit (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 128) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,toStage os.profile a.b 1,1) from .inr (g.copyArea (by decide))))) ?_
  exact Scoped.empty

theorem copyScope2 (e : Loaded load a) (sh : Shape a.input n) (hi : i < 6) (fit : 2+1 ≤ count n i) :
    Scoped os.profile a.b (copyLog2 a.b n i os) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 140) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,fromField a.b n i 2,1) from .inr (.inl (e.source.fieldInside g sh hi fit (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 144) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,toStage os.profile a.b 2,1) from .inr (g.copyArea (by decide))))) ?_
  exact Scoped.empty

theorem copyScope3 (e : Loaded load a) (sh : Shape a.input n) (hi : i < 6) (fit : 3+1 ≤ count n i) :
    Scoped os.profile a.b (copyLog3 a.b n i os) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 148) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.read,fromField a.b n i 3,1) from .inr (.inl (e.source.fieldInside g sh hi fit (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 152) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,toStage os.profile a.b 3,1) from .inr (g.copyArea (by decide))))) ?_
  exact Scoped.empty

theorem widthScope (e : Loaded load a) :
    Scoped os.profile a.b (widthLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 132) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 136) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem sizeScope (e : Loaded load a) :
    Scoped os.profile a.b (sizeLog a.b os) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 156) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed os.profile a.b (.write,a.b.stage os.profile,8) from .inr g.countCell.write))) ?_
  exact Scoped.empty

theorem issueScope (e : Loaded load a) :
    Scoped os.profile a.b (issueLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 160) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 164) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 168) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 172) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem advanceScope (e : Loaded load a) :
    Scoped os.profile a.b (advanceLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 580 := size os a.b
  refine Scoped.cons (g.observed (d := 176) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 180) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 184) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 188) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 192) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem stageScope (e : Loaded load a) (sh : Shape a.input n) (hi : i < 6) :
    Scoped os.profile a.b (stageLog a.b n i os) := by
  have size := sh.width i
  unfold stageLog
  refine Scoped.append (Scoped.append ((copyScope0 e sh hi (by omega)).append (copyScope1 e sh hi (by omega)))
    (widthScope e)) ?_
  split
  · exact Scoped.empty
  · exact (copyScope2 e sh hi (by omega)).append (copyScope3 e sh hi (by omega))

def roundLog (b : Buffers) (x : Input) (n i : Nat) (os : OS) : List Observation :=
  ((stageLog b n i os ++ sizeLog b os ++ issueLog b).map Observation.step ++
    [digitLog b x n i os]) ++ (advanceLog b).map Observation.step

theorem roundBound (b : Buffers) (x : Input) (n i : Nat) (os : OS)
    (sh : Shape x n) (hi : i < 6) : cost (roundLog b x n i os) ≤ 72 := by
  have bound := traceLength (fieldKey os.profile b i (piece x n i)) (sh.fits hi)
  rw [roundLog,cost_append,cost_append,cost_steps,cost_steps,cost_one]
  unfold stageLog digitLog
  simp only [Observation.cost,List.length_append]
  split
  · change 11 + _ + 5 ≤ 72
    omega
  · change 15 + _ + 5 ≤ 72
    omega

theorem round (e : Loaded load a) (sh : Shape a.input n) (hi : i < 6)
    (it : Iteration a s n i 116) :
    ∃ t, Route engine os.profile a.b (children os a.callee) (roundLog a.b a.input n i os) s t ∧
      Iteration a t n (i+1) (if i+1 < 6 then 116 else 196) := by
  obtain ⟨u,path,c,copied⟩ := copyField e sh hi it
  obtain ⟨v,save,sized⟩ := writeSize e sh hi c copied
  obtain ⟨w,jump,issued⟩ := issue e sh hi sized
  obtain ⟨r,child,ret⟩ := runDigits e sh hi issued.frame issued.bank issued.parsed issued.staged
  obtain ⟨t,step,next⟩ := advance e hi issued.cursor ret
  exact ⟨t,.append (.append (.block ((path.append save).append jump)
    (((stageScope e sh hi).append (sizeScope e)).append (issueScope e))) child)
      (.block step (advanceScope e)),next⟩

end Quic.DerTime.ARM64
