import Proofs.QuicFrameCloseARM64Scope
import Proofs.QuicFrameCloseDecision
namespace Quic.FrameClose.ARM64

open Arm64
open Quic.Baseline Quic.FrameClose.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 5000000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {s t : State}


open Quic.HeapAlloc.Registered (offset_in offset_nat inside_offset)
open Quic.StreamFree.Registered (subinside)
open Quic.PTOPeriodUncapped (extent apart connectionSize)
set_option linter.unusedSimpArgs false

def Scheduled (a : Invocation os) (es : List ConnDrain.Registered.Event) :=
  ∃ r, (Quic.ConnDrain.ARM64.model (timerProfile os.profile)).publicView r = publicDrain os.profile a.b (original a) ∧
    (Quic.ConnDrain.ARM64.model (timerProfile os.profile)).schedule r es

theorem scheduled (e : Loaded load a) (h : DrainReady a s) {code : Address}
    (value : wordAt (bytes s.mem) (a.b.peer os.profile) = code)
    {es} (w : drainWitness a s t es) : Scheduled a es := by
  refine ⟨s,?_,w.2.1.1⟩
  have i := drainInputs e h value
  have life := lifeAtEntry h i
  change ConnDrain.Registered.Public.mk (s.pc)
    ⟨Quic.ConnDrain.ARM64.timerBase s.pc,reg s 0,reg s 1,s.sp,reg s 30,
      s.mem.read64 (reg s 1),⟨2,s.mem.read64 (reg s 0 + 2272),
        s.mem.read64 (reg s 0 + 2280),s.mem.read64 (reg s 0 + 2096),0⟩⟩
    (reg s 2) (Quic.ConnDrain.ARM64.lifecycle s) = _
  rw [life,h.pc,h.conn,h.time,h.errorPtr,drainReturn e h,← e.located.resume,drainStack h,timerAddress e,i.now,i.smooth,i.variance,i.delay]
  rfl

theorem sameSchedule {a b : Invocation os} {es fs : List ConnDrain.Registered.Event}
    (ptr : a.b = b.b) (pub : Public os.profile a.b (original a) (original b))
    (x : Scheduled a es) (y : Scheduled b fs) : es = fs := by
  obtain ⟨u,hx,tx⟩ := x
  obtain ⟨v,hy,ty⟩ := y
  have same : ConnDrain.Registered.sameTrace (Quic.ConnDrain.ARM64.model (timerProfile os.profile)) :=
    (coverageChecked os).2.priorContentsIndependent
  rw [← ptr] at hy
  exact same u v es fs (hx.trans (pub.drain.trans hy.symm)) tx ty

end Quic.FrameClose.ARM64
