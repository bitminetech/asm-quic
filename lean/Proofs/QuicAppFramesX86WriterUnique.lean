import Proofs.QuicAppFramesWriterFirst
import Expected.QuicAppFramesX86WriterRun
import Proofs.QuicAppFramesX86Scheduler
namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.AppFrames.State} {c : Control}


variable {layout : WriterMap os.profile} {job job' : Stream} {q' : Quic.AppFrames.State} {t : Cpu}

private theorem extentChange {base ret : Address} {x y : StreamRead.X86_64.State}
    {es : List StreamRead.Access} (n : Nat) (h : StreamRead.X86_64.Steps base ret x es y) :
    StreamRead.X86_64.Steps base ret { x with dstExtent := n } es { y with dstExtent := n } := by
  induction h with
  | returned u pc live => exact .returned _ pc live
  | step ne live fetch exec _ ih => exact .step ne live fetch exec ih

theorem rawWriterRuns
    (loaded : StreamOut.X86_64.Loaded (a.calls (writerSite os.profile)) (writerGuest a layout q job s))
    (img : StreamOut.X86_64.Images (writerGuest a layout q job s) layout.lower ring)
    (k : StreamOut.Registered.Callee) (x y : Cpu)
    (run : (writerSteps (writerGuest a layout q' job' s) layout.lower ring).run k x y) :
    (StreamOut.X86_64.children img).run k x y := by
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
    case payload =>
      obtain ⟨es,path⟩ := sub
      let guest := writerGuest a layout q job s
      let b := StreamOut.Registered.writer guest.b guest.calls layout.lower st transfer
      exact ⟨es,extentChange (b.q.start + b.q.room) path⟩
    all_goals cases os <;> exact sub
  all_goals cases os <;> exact run

theorem writerOccurrence
    (loaded : StreamOut.X86_64.Loaded (a.calls (writerSite os.profile)) (writerGuest a layout q job s))
    (img : StreamOut.X86_64.Images (writerGuest a layout q job s) layout.lower ring)
    {xs : List (StreamOut.Registered.Observation StreamOut.X86_64.Log)}
    (h : StreamOut.X86_64.Complete (writerGuest a layout q job s) img xs t) :
    let log := StreamOut.X86_64.fullLog (writerGuest a layout q job s) ring xs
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

end Quic.AppFrames.X86_64
