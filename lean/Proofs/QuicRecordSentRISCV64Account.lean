import Proofs.QuicRecordSentRISCV64Packet

noncomputable section
namespace Quic.RecordSent.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.RecordSent.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


def accountTrace (a : Invocation) :=
  (initialTrace a ++
    (if a.x.inFlight then (chargeLog a.b a.x).map Observation.step else [])) ++
    (elicitLog a.b).map Observation.step

theorem account (e : Loaded load a) (cov : coverage) :
    ∃ t, Route engine .linuxRV a.b (children a) (accountTrace a) a.initial t ∧
      Control a (accountArena a) t ∧
      t.regs.get? .PC = some (address (buffers a).entry (if a.x.eliciting then 190 else 234)) ∧
      HasWord t 20 (BitVec.ofNat 64 a.x.flags) ∧ (copyEvents a).length ≤ 7 * a.x.refBytes + 9 := by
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

def recoveryTrace (a : Invocation) (es : List PTOPeriod.Event) : List Observation :=
  (spaceSetupLog a.b).map Observation.step ++
    (spaceLog a.b).map Observation.step ++
    [.space (spaceTrace a.b)] ++
    (selectSpaceLog a.b).map Observation.step ++
    (incSpaceLog a.b a.x).map Observation.step ++
    (timeSpaceLog a.b a.x).map Observation.step ++
    (timerSetupLog a.b).map Observation.step ++
    (timerLog a.b).map Observation.step ++
    [.timer es]

theorem recover (e : Loaded load a) (cov : coverage) (yes : a.x.eliciting)
    (c : Control a (accountArena a) s) (pc : s.regs.get? .PC = some (address (buffers a).entry 190))
    (flags : HasWord s 20 (BitVec.ofNat 64 a.x.flags)) :
    ∃ es t, Route engine .linuxRV a.b (children a) (recoveryTrace a es) s t ∧
      Control a (placed a.b (original a) a.x.after) t ∧
      t.regs.get? .PC = some (address (buffers a).entry 234) ∧ TimerPlan a es ∧ es.length ≤ 390 := by
  obtain ⟨_,runspaceSetup,c,pc,arg,res,flags⟩ := spaceSetup e c flags pc
  obtain ⟨_,runspace,k⟩ := enter_space e c flags pc arg res
  obtain ⟨_,runlookup,c,pc,word,flags⟩ := runSpace e k cov
  obtain ⟨_,runselectSpace,c,pc,ptr,flags⟩ := selectSpace e c flags pc word
  obtain ⟨_,runincSpace,c,pc,ptr,flags⟩ := incSpace e c flags pc ptr yes
  obtain ⟨_,runtimeSpace,c,pc,_,flags⟩ := timeSpace e c flags pc ptr
  obtain ⟨_,runtimerSetup,c,pc,arg,now,flags⟩ := timerSetup e c flags pc
  obtain ⟨v,runtimer,k⟩ := enter_timer e c flags pc arg now
  obtain ⟨es,t,r,runrecovery⟩ := k.checked e cov
  refine ⟨es,t,(((((((((Route.block runspaceSetup (spaceSetupLog_scope e)).append (Route.block runspace (spaceLog_scope e))).append runlookup).append (Route.block runselectSpace (selectSpaceLog_scope e))).append (Route.block runincSpace (incSpaceLog_scope e))).append (Route.block runtimeSpace (timeSpaceLog_scope e))).append (Route.block runtimerSetup (timerSetupLog_scope e))).append (Route.block runtimer (timerLog_scope e))).append runrecovery),
    r.control yes,?_,⟨load,v,t,k,e,r⟩,r.bound⟩
  exact r.pc

end Quic.RecordSent.RISCV64
