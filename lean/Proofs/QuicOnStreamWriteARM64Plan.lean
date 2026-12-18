import Proofs.QuicOnStreamWriteARM64Epilogue
import Proofs.QuicOnStreamWriteBaseline

namespace Quic.OnStreamWrite.ARM64

open Arm64
open Quic.Baseline Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 650000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.Slot.Registered (Obs)
attribute [local irreducible] readLE Input.chunk Input.offset Input.flags Input.Ignored Input.Fits
  Input.tail Input.base Input.written Input.limit Input.count pick allocKey resetKey

def rejected (a : Invocation os) (xs : List Observation) :=
  ∃ es, Rejection a es ∧ xs = rejectPath a es

def ending (a : Invocation os) (xs : List Observation) :=
  if a.x.Ignored then xs = []
  else if a.x.Fits then
    ∃ tail, xs = allocationLog a ++ tail ∧
      (if a.x.chunk = 0 then rejected a tail else tail = successLog a)
  else rejected a xs

def plan (a : Invocation os) (log : List Observation) :=
  ∃ es tail, LookupLog a es ∧ ending a tail ∧
    log = (prefixLog a.b a.x es ++ tail) ++ (finalLog a.b).map Observation.step

variable {d : Invocation os}

theorem prefix_same {es fs : List Obs} (l : LookupLog a es) (r : LookupLog d fs)
    (eq : a.b = d.b) (pub : Public a.x d.x) :
    prefixLog a.b a.x es = prefixLog d.b d.x fs := by
  have same := lookup_trace l r eq pub.lookup
  have gate : gateLog d.b a.x = gateLog d.b d.x := by
    by_cases nz : a.x.offset = 0
    · simp [gateLog,nz,← pub.offset]
    · have test : a.x.flags &&& 2064 ≠ 0 ↔ d.x.flags &&& 2064 ≠ 0 := by
        rw [mask,mask,pub.send nz,pub.reset nz]
      simp only [gateLog,pub.offset,test,flagLog,flagAt,streamPtr]
  simp only [prefixLog,eq,same,gate,pub.ignored]
  by_cases ig : d.x.Ignored
  · simp only [if_pos ig]
  have nz : a.x.offset ≠ 0 := fun h => ig (pub.ignored.mp (by unfold Input.Ignored;exact .inl h))
  simp only [if_neg ig,checkLog,spanFull,pub.written nz,pub.count,spanLog,queueLog,streamPtr,pub.offset]

theorem rejected_same {xs ys} (h : rejected a xs) (k : rejected d ys)
    (eq : a.b = d.b) (pub : Public a.x d.x) : xs = ys := by
  obtain ⟨es,⟨v,nz,shape,_⟩,rfl⟩ := h
  obtain ⟨fs,⟨u,ny,other,_⟩,rfl⟩ := k
  rw [eq,pub.reset_key os.profile d.b v u nz ny] at shape
  rw [rejectPath,rejectPath,eq,Quic.StreamResetLocal.ARM64.shapeUnique shape other]

theorem ending_same {xs ys} (h : ending a xs) (k : ending d ys)
    (eq : a.b = d.b) (pub : Public a.x d.x) : xs = ys := by
  unfold ending at h k
  by_cases ig : a.x.Ignored
  · rw [if_pos ig] at h; rw [if_pos (pub.ignored.mp ig)] at k
    exact h.trans k.symm
  rw [if_neg ig] at h
  rw [if_neg (mt pub.ignored.mpr ig)] at k
  have nz : a.x.offset ≠ 0 := fun bad => ig (by unfold Input.Ignored;exact .inl bad)
  by_cases fits : a.x.Fits
  · rw [if_pos fits] at h
    rw [if_pos ((pub.fits nz).mp fits)] at k
    obtain ⟨l,rfl,lp⟩ := h
    obtain ⟨r,rfl,rp⟩ := k
    obtain ⟨chosen,key,chunk⟩ := pub.allocator nz os.profile d.b
    have alloc : allocationLog a = allocationLog d := by
      simp only [allocationLog,allocEvents,eq,chosen,key]
    rw [alloc]
    apply congrArg (fun v => allocationLog d ++ v)
    rw [chunk] at lp
    by_cases zero : d.x.chunk = 0
    · rw [if_pos zero] at lp rp
      exact rejected_same lp rp eq pub
    rw [if_neg zero] at lp rp
    rw [lp,rp]
    simp only [successLog,enqueueLog,initLog,chunkPtr,copyEvents,payload,Buffers.copyBuffers,
      chainLog,inspectLog,attachLog,extendLog,publishLog,tailPtr,streamPtr,eq,chunk,pub.offset,pub.tail nz,pub.count]
  · rw [if_neg fits] at h
    rw [if_neg (mt (pub.fits nz).mpr fits)] at k
    exact rejected_same h k eq pub

attribute [local irreducible] prefixLog ending finalLog

theorem paired {xs ys} (h : plan a xs) (k : plan d ys)
    (eq : a.b = d.b) (pub : Public a.x d.x) : xs = ys := by
  obtain ⟨_,_,l,first,rfl⟩ := h
  obtain ⟨_,_,r,last,rfl⟩ := k
  rw [prefix_same l r eq pub,ending_same first last eq pub,eq]

end Quic.OnStreamWrite.ARM64
