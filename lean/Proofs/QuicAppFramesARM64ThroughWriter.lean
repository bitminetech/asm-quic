import Proofs.QuicAppFramesLift
import Proofs.QuicAppFramesARM64WriterResume
namespace Quic.AppFrames.ARM64
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.AppFrames.State} {c : Control}


variable {next : Address} {job : Stream} {xs : List Slot} {layout : WriterMap os.profile} {m : Bytes}

abbrev StreamLog := Sum IndexLog WriterLog

def streamCharge (p : Profile) : StreamLog → Nat := indexCharge (writerCost p)

def streamChildren (a : Invocation os) (layout : WriterMap os.profile) (ring : Load os.profile) :=
  indexChildren a (writerChild a layout ring)

def dispatchLog (p : Profile) (b : Buffers) (log : WriterLog) : List (Observation StreamLog) :=
  (stageLog p b).map Observation.step ++
    ([callEvent b .stream].map Observation.step ++
      ([.nested .stream (.inr log)] ++ (writerResumeLog p b).map Observation.step))

theorem throughWriter (e : Loaded l a) (z : WriterImage a layout ring)
    (h : Active a s 824 q.wire.length)
    (bank : Installed os.profile a.b m (bytes s.mem) (dataSlots a))
    (link : reg s 24 = next)
    (ptr : reg s 0 = a.b.stream job.source.slot)
    (data : DataView os.profile a.b (bytes a.initial.mem) m q (StreamSlot job :: xs))
    (hx : StreamSlot job ∈ a.b.slots) (original : job.view = originalView a.b (bytes a.initial.mem))
    (later : ∀ y ∈ xs, y ∈ a.b.slots ∧ y.index ≠ job.source.slot) :
    ∃ (t u : Arm64.State) (log : WriterLog), let final := AppFrames.visit (readRequest a.b (bytes a.initial.mem)) q (.assigned job)
               Route engine os.profile a.b (streamChildren a layout ring) (dispatchLog os.profile a.b log) s t ∧
               WriterObserved a layout ring q job log ∧
               cost (streamCharge os.profile) (dispatchLog os.profile a.b log) ≤
                 168*a.b.q.arena + 48*job.source.queue.written + 6412 ∧
               DataView os.profile a.b (bytes a.initial.mem) (bytes u.mem) final xs ∧
               AtIndex a t (bytes u.mem) final.wire.length next := by
  obtain ⟨v,path,pre,scope⟩ := stageWriter (job := job) e h bank link ptr data
  obtain ⟨call,live⟩ := enterWriter e z pre
  obtain ⟨u,log,run,obs,bound,post⟩ := live.run e z data hx original
  obtain ⟨active,kept,report,saved⟩ := pre.back e hx data.room live post
  obtain ⟨t,back,atIndex,safe⟩ := writerResume e active kept report saved
  have geom := e.geometry.writerGeometry e.incoming.1 e.located e.link z.text data.room data.within.count hx
  have result := data.writer e.geometry geom hx live.bank later post.effect
  have nested := run.useWriter (d := streamChildren a layout ring) Sum.inr
    (fun _ _ => Iff.rfl) (fun _ _ _ h => h)
  refine ⟨t,u,log,.append (.block path scope)
    (.append (.block call (callScope e .stream)) (.append nested (.block back safe))),obs,?_,result,?_⟩
  · have size : (stageLog os.profile a.b).length = 13 := rfl
    have tail : (writerResumeLog os.profile a.b).length = 3 := rfl
    simp only [dispatchLog,costAppend,costSteps,size,tail]
    change 13 + (1 + ((writerCost os.profile log + 0) + 3)) ≤ _
    omega
  · have eq : runStream (readRequest a.b (bytes a.initial.mem)) q job = runStream a.b.q q job := by
      simp only [runStream,source,readRequest,request,State.room]
    simp only [AppFrames.visit,List.length_append,eq]
    exact atIndex

end Quic.AppFrames.ARM64
