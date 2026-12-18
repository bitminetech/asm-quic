import Proofs.QuicRecordSentBaseline
import Proofs.QuicRecordSentARM64Calls
import Proofs.QuicRecordSentARM64Bounds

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


set_option maxHeartbeats 1600000

theorem entryLog_scope (e : Loaded load a) : Scoped os.profile a.b (entryLog a.b) :=
  ((pushLog_scope e).append (connectLog_scope e)).append (recordLog_scope e)

theorem startView (e : Loaded load a) (c : Control a (original a) s) :
    Control a (placed a.b (original a) a.x.arena) s :=
  ⟨c.frame,c.view.initial e.geometry e.input,c.spill,c.live,c.vector,c.thread,c.fpsr,c.reserved,
    c.sp,c.state,c.request,c.conn⟩

def initialTrace (a : Invocation os) : List Observation :=
  (entryLog a.b).map Observation.step ++
    [.record (ringTrace a.b a.x os)] ++
    (loadSlotLog a.b).map Observation.step ++
    (reserveSlotLog a.b a.x).map Observation.step ++
    (numberSlotLog a.b a.x).map Observation.step ++
    (stampSlotLog a.b a.x).map Observation.step ++
    (packSlotLog a.b a.x).map Observation.step ++
    (copySetupLog a.b).map Observation.step ++
    (copyCallLog a.b).map Observation.step ++
    [.copy (copyEvents a)] ++
    (flightLog a.b).map Observation.step

theorem recordPacket (e : Loaded load a) (cov : coverage os) :
    ∃ t, Route engine os.profile a.b (children a) (initialTrace a) a.initial t ∧
      Control a (copyArena a) t ∧
      t.pc = (buffers a).entry + BitVec.ofNat 64 (if a.x.inFlight then 156 else 172) ∧
      reg t 22 = BitVec.ofNat 64 a.x.flags ∧ (copyEvents a).length ≤ 7 * a.x.refBytes + 9 := by
  obtain ⟨_,runentry,k⟩ := to_record e
  obtain ⟨_,runrecord,c,pc,slot⟩ := runRecord e k cov
  obtain ⟨_,runloadSlot,c,pc,ptr⟩ := loadSlot e c pc slot
  obtain ⟨_,runreserveSlot,c,pc,ptr⟩ := reserveSlot e (startView e c) pc ptr
  obtain ⟨_,runnumberSlot,c,pc,ptr⟩ := numberSlot e c pc ptr
  obtain ⟨_,runstampSlot,c,pc,ptr⟩ := stampSlot e c pc ptr
  obtain ⟨_,runpackSlot,c,pc,ptr,flags,count⟩ := packSlot e c pc ptr
  obtain ⟨_,runcopySetup,c,pc,flags,dst,src,size,amount⟩ := copySetup e c pc ptr flags count
  obtain ⟨_,runcopyCall,k⟩ := enter_copy e c flags amount pc dst src size
  obtain ⟨_,d⟩ := copy_exec cov e k
  have runcopy := copy_route (congrArg some k.pc) d.witness
  obtain ⟨c,flags,pc⟩ := d.control e k
  obtain ⟨t,runflight,c,pc,flags⟩ := flightTest e c pc flags
  exact ⟨t,(((((((((((Route.block runentry (entryLog_scope e)).append runrecord).append (Route.block runloadSlot (loadSlotLog_scope e))).append (Route.block runreserveSlot (reserveSlotLog_scope e))).append (Route.block runnumberSlot (numberSlotLog_scope e))).append (Route.block runstampSlot (stampSlotLog_scope e))).append (Route.block runpackSlot (packSlotLog_scope e))).append (Route.block runcopySetup (copySetupLog_scope e))).append (Route.block runcopyCall (copyCallLog_scope e))).append runcopy).append (Route.block runflight (flightLog_scope e))),c,pc,flags,d.bound⟩

end Quic.RecordSent.ARM64
