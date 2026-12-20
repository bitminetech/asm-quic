import Proofs.QuicAppFramesWriterFirst
import Expected.QuicAppFramesARM64WriterRun
import Proofs.QuicAppFramesARM64Scheduler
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


variable {layout : WriterMap os.profile} {job job' : Stream} {q' : Quic.AppFrames.State} {t : Arm64.State}

theorem rawWriterRuns
    (loaded : StreamOut.ARM64.Loaded (a.calls (writerSite os.profile)) (writerGuest a layout q job s))
    (img : StreamOut.ARM64.Images (writerGuest a layout q job s) layout.lower ring)
    (k : StreamOut.Registered.Callee) (x y : Arm64.State)
    (run : (writerSteps (writerGuest a layout q' job' s) layout.lower ring).run k x y) :
    (StreamOut.ARM64.children img).run k x y := by
  cases k
  case frame =>
    obtain ⟨eq,st,transfer,first⟩ := run
    refine ⟨eq,st,transfer,?_⟩
    refine changeWriterLayout ?_ ?_ ?_ ?_ first
    · rfl
    · rfl
    · rfl
    intro kind u v sub
    cases kind
    all_goals cases os <;> exact sub
  all_goals cases os <;> exact run

theorem writerOccurrence
    (loaded : StreamOut.ARM64.Loaded (a.calls (writerSite os.profile)) (writerGuest a layout q job s))
    (img : StreamOut.ARM64.Images (writerGuest a layout q job s) layout.lower ring)
    {xs : List (StreamOut.Registered.Observation StreamOut.ARM64.Log)}
    (h : StreamOut.ARM64.Complete (writerGuest a layout q job s) img xs t) :
    let log := StreamOut.ARM64.fullLog (writerGuest a layout q job s) ring xs
    writerRun a layout ring s t ∧ writerChecked a layout ring s t log ∧
      ∀ u, writerRun a layout ring s u → t = u := by
  intro log
  refine ⟨⟨q,job,?_⟩,⟨q,job,loaded,img,h.route⟩,?_⟩
  · exact reindexWriter (fun k x y hr => by
      cases k
      all_goals exact hr) h.first
  · rintro u ⟨state,transfer,first⟩
    exact h.unique u (reindexWriter
      (rawWriterRuns (q' := state) (job' := transfer) loaded img) first)

end Quic.AppFrames.ARM64
