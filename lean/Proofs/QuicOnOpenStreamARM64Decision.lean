import Proofs.QuicOnOpenStreamARM64Status

namespace Quic.OnOpenStream.ARM64

open Arm64
open Quic.Baseline Quic.OnOpenStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}

open Quic.Slot.Registered (Obs)

def creationLog (b : Buffers) (x : Input) (os : OS) :=
  ((stageLog b ++ createLog b).map Observation.step ++
    [.create (createTrace b x os)]) ++ (newTest b).map Observation.step

def initialLog (b : Buffers) (x : Input) (es : List Obs) (os : OS) :=
  (lookupLog b es ++ (gateLog b x).map Observation.step) ++
    (if x.Active then creationLog b x os else [])

theorem initial_public {a' : Invocation os} {es fs} (h : LookupLog a es) (k : LookupLog a' fs)
    (eq : a.b = a'.b) (pub : Public a.x a'.x) :
    initialLog a.b a.x es os = initialLog a'.b a'.x fs os := by
  unfold initialLog
  rw [eq,lookup_trace h k eq pub,gate_public pub]
  by_cases active : a.x.Active
  · rw [if_pos active,if_pos (pub.active.mp active)]
    unfold creationLog createTrace
    rw [creationKey_same pub active]
  · rw [if_neg active,if_neg (mt pub.active.mpr active)]

def Decision (a : Invocation os) (t : State) :=
  (a.x.opened = none ∧ Control a (original a) t ∧ t.pc = (buffers a).entry + BitVec.ofNat 64 120) ∨
  (t.pc = (buffers a).entry + BitVec.ofNat 64 104 ∧ Control a (bytes t.mem) t ∧
    wordAt (bytes t.mem) (a.b.request os.profile) = a.x.offset ∧ ∃ i, Installed a.b a.x (bytes t.mem) i)

theorem prepare (e : Loaded load a) :
    ∃ t es, LookupLog a es ∧ Route engine os.profile a.b (children a)
      (initialLog a.b a.x es os) a.initial t ∧
      (a.x.Active → (createTrace a.b a.x os).length ≤ StreamNew.Registered.fuel a.x.layout) ∧
      Decision a t := by
  obtain ⟨u,es,lookup,log,held,pc,word⟩ := execute_lookup e
  obtain ⟨v,path,scope,c,next,offset⟩ := gate e held pc word
  have entry := lookup.append (.block path scope)
  unfold initialLog
  unfold gatePC at next
  by_cases active : a.x.Active
  · rw [if_pos active] at next ⊢
    obtain ⟨s,stage,ready⟩ := creation_launch e c next offset
    obtain ⟨z,w⟩ := child_run e ready active
    obtain ⟨run,bound⟩ := child_route e ready active w
    have through := (Route.block (c := children a) stage
      ((stage_scope e).append (create_scope e))).append run
    obtain ⟨pcz,failure|success⟩ := child_outcome e ready active w
    · obtain ⟨no,keep,status⟩ := failure
      obtain ⟨t,test,ctl,_,dest,_⟩ := newTest_1 e keep pcz status
      exact ⟨t,es,log,entry.append (through.append (.block test (newTest_scope e))),
        fun _ => bound,.inl ⟨no,ctl,dest⟩⟩
    · obtain ⟨status,keep,off,found⟩ := success
      obtain ⟨t,test,ctl,same,dest,_⟩ := newTest_0 e keep pcz status
      refine ⟨t,es,log,entry.append (through.append (.block test (newTest_scope e))),
        fun _ => bound,.inr ⟨dest,?_⟩⟩
      rw [same]
      exact ⟨ctl,off,found⟩
  · rw [if_neg active] at next ⊢
    refine ⟨v,es,log,?_,fun h => (active h).elim,
      .inl ⟨by simp [Input.opened,active],c,next⟩⟩
    rw [List.append_nil];exact entry

end Quic.OnOpenStream.ARM64
