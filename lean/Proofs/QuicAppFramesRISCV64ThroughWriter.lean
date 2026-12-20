import Proofs.QuicAppFramesLift
import Proofs.QuicAppFramesRISCV64WriterResume
noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.AppFrames.State} {c : Control}


variable {next : Address} {job : Stream} {xs : List Slot} {layout : WriterMap .linuxRV} {m : Bytes}

abbrev StreamLog := Sum IndexLog WriterLog

def streamCharge (p : Profile) : StreamLog → Nat := indexCharge (writerCost p)

def streamChildren (a : Invocation) (layout : WriterMap .linuxRV) (ring : Load .linuxRV) :=
  indexChildren a (writerChild a layout ring)

def dispatchLog (b : Buffers) (log : WriterLog) : List (Observation StreamLog) :=
  (stageLog b).map Observation.step ++
    ([callEvent b .stream].map Observation.step ++
      ([.nested .stream (.inr log)] ++ (writerResumeLog b).map Observation.step))

theorem throughWriter (e : Loaded l a) (z : WriterImage a layout ring)
    (h : Active l a s 680 q.wire.length)
    (bank : Installed .linuxRV a.b m (bytes a s) (dataSlots a))
    (link : HasWord s 22 (next))
    (ptr : HasWord s 10 (a.b.stream job.source.slot))
    (data : DataView .linuxRV a.b (bytes a a.initial) m q (StreamSlot job :: xs))
    (hx : StreamSlot job ∈ a.b.slots) (original : job.view = originalView a.b (bytes a a.initial))
    (later : ∀ y ∈ xs, y ∈ a.b.slots ∧ y.index ≠ job.source.slot) :
    ∃ (t u : RAMMachine) (log : WriterLog), let final := AppFrames.visit (readRequest a.b (bytes a a.initial)) q (.assigned job)
               Route engine .linuxRV a.b (streamChildren a layout ring) (dispatchLog a.b log) s t ∧
               WriterObserved a layout ring q job log ∧
               cost (streamCharge .linuxRV) (dispatchLog a.b log) ≤
                 168*a.b.q.arena + 48*job.source.queue.written + 6412 ∧
               DataView .linuxRV a.b (bytes a a.initial) (bytes a u) final xs ∧
               AtIndex l a t (bytes a u) final.wire.length next := by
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
  · have size : (stageLog a.b).length = 15 := rfl
    have tail : (writerResumeLog a.b).length = 3 := rfl
    simp only [dispatchLog,costAppend,costSteps,size,tail]
    change 15 + (1 + ((writerCost .linuxRV log + 0) + 3)) ≤ _
    omega
  · have eq : runStream (readRequest a.b (bytes a a.initial)) q job = runStream a.b.q q job := by
      simp only [runStream,source,readRequest,request,State.room]
    simp only [AppFrames.visit,List.length_append,eq]
    exact atIndex

end Quic.AppFrames.RISCV64
