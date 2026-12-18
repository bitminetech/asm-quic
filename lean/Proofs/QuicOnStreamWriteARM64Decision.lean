import Proofs.QuicOnStreamWriteARM64Queue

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

theorem span_scope (e : Loaded load a) (nz : a.x.offset ≠ 0) :
    Scoped os.profile a.b (spanLog a.b a.x) := by
  have hit := (e.input.written e.geometry nz).1
  have size : (a.b.code os.profile).size = 288 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 80) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inl hit)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 84) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 88) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 92) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 96) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem queue_scope (e : Loaded load a) (nz : a.x.offset ≠ 0) :
    Scoped os.profile a.b (queueLog a.b a.x) := by
  have hit := (e.input.base e.geometry nz).1
  have limit := (e.input.limit e.geometry).1
  have size : (a.b.code os.profile).size = 288 := by cases os <;> rfl
  refine Scoped.cons (e.geometry.observed (d := 100) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inl hit)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 104) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 108) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 112) (w := 4) (by rw [size];decide) (by decide) (singleAccess (.inr (.inl limit)))) ?_
  refine Scoped.cons (e.geometry.observed (d := 116) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  refine Scoped.cons (e.geometry.observed (d := 120) (w := 4) (by rw [size];decide) (by decide) noAccess) ?_
  exact Scoped.empty

def checkLog (b : Buffers) (x : Input) :=
  if spanFull x then spanLog b x else spanLog b x ++ queueLog b x

def checkPC (x : Input) := if x.Fits then 124 else 244

theorem limits (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 80) (nz : a.x.offset ≠ 0) (live : Live a s)
    (word : wordAt (bytes s.mem) (a.b.locator os.profile) = a.x.offset) :
    ∃ t, Runs a (checkLog a.b a.x) s t ∧ Scoped os.profile a.b (checkLog a.b a.x) ∧
      Control a (original a) t ∧ t.pc = (buffers a).entry + BitVec.ofNat 64 (checkPC a.x) ∧
      wordAt (bytes t.mem) (a.b.locator os.profile) = a.x.offset ∧ Live a t := by
  obtain ⟨u,path,ctl,m,mid,l,prior⟩ := span_test (stop := spanFull a.x) e c pc nz live Iff.rfl
  have held : wordAt (bytes u.mem) (a.b.locator os.profile) = a.x.offset := by
    rw [m]; exact word
  have fits := e.input.fits nz
  unfold checkPC checkLog
  by_cases full : spanFull a.x
  · have no : ¬ a.x.Fits := fun ok => (fits.mp ok).1 full
    rw [if_pos full,if_neg no]
    rw [if_pos full] at mid
    exact ⟨u,path,span_scope e nz,ctl,mid,held,l⟩
  rw [if_neg full]
  rw [if_neg full] at mid
  obtain ⟨t,last,out,mem,next,done⟩ := queue_test (stop := queueFull a.x) e ctl mid nz l prior Iff.rfl
  refine ⟨t,path.append last,(span_scope e nz).append (queue_scope e nz),out,?_,?_,done⟩
  · by_cases q : queueFull a.x
    · rw [if_pos q] at next
      rw [if_neg (show ¬ a.x.Fits from fun ok => (fits.mp ok).2 q)]
      exact next
    · rw [if_neg q] at next
      rw [if_pos (fits.mpr ⟨full,q⟩)]
      exact next
  · rw [mem]; exact held

open Quic.Slot.Registered (Obs)

def prefixLog (b : Buffers) (x : Input) (es : List Obs) :=
  lookupTrace b es ++ (gateLog b x).map Observation.step ++
    (if x.Ignored then [] else (checkLog b x).map Observation.step)

def decisionPC (x : Input) := if x.Ignored then 264 else checkPC x

theorem prepare (e : Loaded load a) :
    ∃ t es, Route engine os.profile a.b (children a) (prefixLog a.b a.x es) a.initial t ∧
      LookupLog a es ∧ Control a (original a) t ∧ t.pc = (buffers a).entry + BitVec.ofNat 64 (decisionPC a.x) ∧
      wordAt (bytes t.mem) (a.b.locator os.profile) = a.x.offset ∧ (¬ a.x.Ignored → Live a t) := by
  obtain ⟨s,es,run,checked,c,pc,word⟩ := execute_lookup e
  obtain ⟨u,path,scope,f,next,stored,l⟩ := gate e c pc word
  have first := run.append (.block path scope)
  unfold prefixLog decisionPC
  unfold gatePC at next
  by_cases skip : a.x.Ignored
  · simp only [if_pos skip,List.append_nil]
    rw [if_pos skip] at next
    exact ⟨u,es,first,checked,f,next,stored,l⟩
  rw [if_neg skip,if_neg skip]
  rw [if_neg skip] at next
  have nz : a.x.offset ≠ 0 := fun zero => skip (.inl zero)
  obtain ⟨t,p,sc,final,last,w,done⟩ := limits e f next nz (l skip) stored
  exact ⟨t,es,first.append (.block p sc),checked,final,last,w,fun _ => done⟩

end Quic.OnStreamWrite.ARM64
