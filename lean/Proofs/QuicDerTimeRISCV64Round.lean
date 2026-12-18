import Proofs.QuicDerTimeRISCV64Issue
import Proofs.QuicDerTimeScope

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

variable {n i : Nat}

theorem copyScope0 (e : Loaded load a) (sh : Shape a.input n) (hi : i < 6) (fit : 0+1 ≤ count n i) :
    Scoped .linuxRV a.b (copyLog0 a.b n i) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 104) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,fromField a.b n i 0,1) from .inr (.inl (e.source.fieldInside g sh hi fit (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 108) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,toStage .linuxRV a.b 0,1) from .inr (g.copyArea (by decide))))) ?_
  exact Scoped.empty

theorem copyScope1 (e : Loaded load a) (sh : Shape a.input n) (hi : i < 6) (fit : 1+1 ≤ count n i) :
    Scoped .linuxRV a.b (copyLog1 a.b n i) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 112) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,fromField a.b n i 1,1) from .inr (.inl (e.source.fieldInside g sh hi fit (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 116) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,toStage .linuxRV a.b 1,1) from .inr (g.copyArea (by decide))))) ?_
  exact Scoped.empty

theorem copyScope2 (e : Loaded load a) (sh : Shape a.input n) (hi : i < 6) (fit : 2+1 ≤ count n i) :
    Scoped .linuxRV a.b (copyLog2 a.b n i) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 126) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,fromField a.b n i 2,1) from .inr (.inl (e.source.fieldInside g sh hi fit (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 130) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,toStage .linuxRV a.b 2,1) from .inr (g.copyArea (by decide))))) ?_
  exact Scoped.empty

theorem copyScope3 (e : Loaded load a) (sh : Shape a.input n) (hi : i < 6) (fit : 3+1 ≤ count n i) :
    Scoped .linuxRV a.b (copyLog3 a.b n i) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 134) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,fromField a.b n i 3,1) from .inr (.inl (e.source.fieldInside g sh hi fit (by decide)))))) ?_
  refine Scoped.cons (g.observed (d := 138) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,toStage .linuxRV a.b 3,1) from .inr (g.copyArea (by decide))))) ?_
  exact Scoped.empty

theorem widthScope (e : Loaded load a) :
    Scoped .linuxRV a.b (widthLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 120) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 122) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem sizeScope (e : Loaded load a) :
    Scoped .linuxRV a.b (sizeLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 142) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write,a.b.stage .linuxRV,8) from .inr g.countCell.write))) ?_
  exact Scoped.empty

theorem issueScope (e : Loaded load a) :
    Scoped .linuxRV a.b (issueLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 144) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 146) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 148) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 150) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem advanceScope (e : Loaded load a) :
    Scoped .linuxRV a.b (advanceLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 484 := rfl
  refine Scoped.cons (g.observed (d := 154) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 156) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 158) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 160) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem stageScope (e : Loaded load a) (sh : Shape a.input n) (hi : i < 6) :
    Scoped .linuxRV a.b (stageLog a.b n i) := by
  have size := sh.width i
  unfold stageLog
  refine Scoped.append (Scoped.append ((copyScope0 e sh hi (by omega)).append (copyScope1 e sh hi (by omega)))
    (widthScope e)) ?_
  split
  · exact Scoped.empty
  · exact (copyScope2 e sh hi (by omega)).append (copyScope3 e sh hi (by omega))

def roundLog (b : Buffers) (x : Input) (n i : Nat) : List Observation :=
  ((stageLog b n i ++ sizeLog b ++ issueLog b).map Observation.step ++
    [digitLog b x n i]) ++ (advanceLog b).map Observation.step

theorem roundBound (b : Buffers) (x : Input) (n i : Nat)
    (sh : Shape x n) (hi : i < 6) : cost (roundLog b x n i) ≤ 72 := by
  have bound := traceLength (fieldKey .linuxRV b i (piece x n i)) (sh.fits hi)
  rw [roundLog,cost_append,cost_append,cost_steps,cost_steps,cost_one]
  unfold stageLog digitLog
  simp only [Observation.cost,List.length_append]
  split
  · change 11 + _ + 4 ≤ 72
    omega
  · change 15 + _ + 4 ≤ 72
    omega

theorem round (e : Loaded load a) (sh : Shape a.input n) (hi : i < 6)
    (it : Iteration a s n i 104) :
    ∃ t, Route engine .linuxRV a.b (children a.callee) (roundLog a.b a.input n i) s t ∧
      Iteration a t n (i+1) (if i+1 < 6 then 104 else 164) := by
  obtain ⟨u,path,c,copied⟩ := copyField e sh hi it
  obtain ⟨v,save,sized⟩ := writeSize e sh hi c copied
  obtain ⟨w,jump,issued⟩ := issue e sh hi sized
  obtain ⟨r,child,ret⟩ := runDigits e sh hi issued.frame issued.bank issued.parsed issued.staged
  obtain ⟨t,step,next⟩ := advance e hi issued.cursor issued.stack ret
  exact ⟨t,.append (.append (.block ((path.append save).append jump)
    (((stageScope e sh hi).append (sizeScope e)).append (issueScope e))) child)
      (.block step (advanceScope e)),next⟩

end Quic.DerTime.RISCV64
