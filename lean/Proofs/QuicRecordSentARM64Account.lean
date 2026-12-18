import Proofs.QuicRecordSentARM64Packet

namespace Quic.RecordSent.ARM64

open Arm64
open Quic.Baseline Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


def accountTrace (a : Invocation os) :=
  (initialTrace a ++
    (if a.x.inFlight then (chargeLog a.b a.x).map Observation.step else [])) ++
    (elicitLog a.b).map Observation.step

theorem account (e : Loaded load a) (cov : coverage os) :
    ∃ t, Route engine os.profile a.b (children a) (accountTrace a) a.initial t ∧
      Control a (accountArena a) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 (if a.x.eliciting then 180 else 232) ∧
      reg t 22 = BitVec.ofNat 64 a.x.flags ∧ (copyEvents a).length ≤ 7 * a.x.refBytes + 9 := by
  obtain ⟨s,path,c,pc,f,bound⟩ := recordPacket e cov
  unfold accountTrace
  by_cases yes : a.x.inFlight
  · rw [if_pos yes] at pc ⊢
    obtain ⟨_,added,c,pc,f⟩ := charge e c pc f yes
    obtain ⟨t,test,c,pc,f⟩ := elicitTest e c pc f
    refine ⟨t,(path.append (.block added (chargeLog_scope e))).append
      (.block test (elicitLog_scope e)),?_,pc,f,bound⟩
    simpa only [accountArena,Input.accounted,if_pos yes] using c
  · rw [if_neg yes] at pc ⊢
    rw [List.append_nil]
    obtain ⟨t,test,c,pc,f⟩ := elicitTest e c pc f
    refine ⟨t,path.append (.block test (elicitLog_scope e)),?_,pc,f,bound⟩
    simpa only [accountArena,Input.accounted,if_neg yes,copyArena] using c

def recoveryTrace (a : Invocation os) (es : List (Address × List (Address × Nat) × List (Address × Nat))) : List Observation :=
  (spaceSetupLog a.b).map Observation.step ++
    (spaceLog a.b).map Observation.step ++
    [.space (spaceTrace a.b os)] ++
    (selectSpaceLog a.b).map Observation.step ++
    (incSpaceLog a.b a.x).map Observation.step ++
    (timeSpaceLog a.b a.x).map Observation.step ++
    (timerSetupLog a.b).map Observation.step ++
    (timerLog a.b).map Observation.step ++
    [.timerPairs es]

theorem recover (e : Loaded load a) (cov : coverage os) (yes : a.x.eliciting)
    (c : Control a (accountArena a) s) (pc : s.pc = (buffers a).entry + BitVec.ofNat 64 180)
    (flags : reg s 22 = BitVec.ofNat 64 a.x.flags) :
    ∃ es t, Route engine os.profile a.b (children a) (recoveryTrace a es) s t ∧
      Control a (placed a.b (original a) a.x.after) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 232 ∧ TimerPlan a es ∧ es.length ≤ 365 := by
  obtain ⟨_,runspaceSetup,c,pc,arg,res⟩ := spaceSetup e c pc
  obtain ⟨_,runspace,k⟩ := enter_space e c pc arg res
  obtain ⟨_,runlookup,c,pc,word⟩ := runSpace e k cov
  obtain ⟨_,runselectSpace,c,pc,ptr⟩ := selectSpace e c pc word
  obtain ⟨_,runincSpace,c,pc,ptr⟩ := incSpace e c pc ptr yes
  obtain ⟨_,runtimeSpace,c,pc,_⟩ := timeSpace e c pc ptr
  obtain ⟨_,runtimerSetup,c,pc,arg,now⟩ := timerSetup e c pc
  obtain ⟨v,runtimer,k⟩ := enter_timer e c pc arg now
  obtain ⟨es,t,r,runrecovery⟩ := k.checked e cov
  refine ⟨es,t,(((((((((Route.block runspaceSetup (spaceSetupLog_scope e)).append (Route.block runspace (spaceLog_scope e))).append runlookup).append (Route.block runselectSpace (selectSpaceLog_scope e))).append (Route.block runincSpace (incSpaceLog_scope e))).append (Route.block runtimeSpace (timeSpaceLog_scope e))).append (Route.block runtimerSetup (timerSetupLog_scope e))).append (Route.block runtimer (timerLog_scope e))).append runrecovery),
    r.control yes,?_,⟨load,v,t,k,e,r⟩,r.bound⟩
  cases os <;> exact r.pc

end Quic.RecordSent.ARM64
