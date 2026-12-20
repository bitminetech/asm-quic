import Proofs.QuicStreamOutWriterFirst
import Expected.QuicStreamOutX86WriterRun
import Proofs.QuicStreamFrameX86Complete
import Proofs.QuicStreamOutX86WriterGrant

namespace Quic.StreamOut.X86_64
open X86
open Quic.Baseline Quic.StreamOut.Registered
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

variable {q : Quic.StreamOut.State} {c : Control}


variable {layout : WriterMap os.profile} {job : Transfer} {m : Bytes}
    {slots : List (Nat × Address)}


variable {t : Cpu} {q' : Quic.StreamOut.State} {job' : Transfer}

private theorem extentChange {base ret : Address} {x y : StreamRead.X86_64.State}
    {es : List StreamRead.Access} (n : Nat) (h : StreamRead.X86_64.Steps base ret x es y) :
    StreamRead.X86_64.Steps base ret { x with dstExtent := n } es { y with dstExtent := n } := by
  induction h with
  | returned u pc live => exact .returned _ pc live
  | step ne live fetch exec _ ih => exact .step ne live fetch exec ih

theorem rawWriterRuns
    (img : StreamFrame.X86_64.Images (writerGuest a layout q job s) ring)
    (k : StreamFrame.Registered.Callee) (x y : Cpu)
    (run : (writerSteps (writerGuest a layout q' job' s) ring).run k x y) :
    (StreamFrame.X86_64.children img).run k x y := by
  cases k
  · cases os <;> exact run
  · exact run
  · exact run
  · obtain ⟨es,path⟩ := run
    let b := writer a.b a.calls layout q job
    exact ⟨es,extentChange (b.q.start + b.q.room) path⟩
  · exact run
  · exact run

theorem writerOccurrence
    (loaded : StreamFrame.X86_64.Loaded (a.calls (writerSite os.profile)) (writerGuest a layout q job s))
    (img : StreamFrame.X86_64.Images (writerGuest a layout q job s) ring)
    {log : WriterLog}
    (h : StreamFrame.X86_64.Complete (writerGuest a layout q job s) (StreamFrame.X86_64.children img) log t) :
    writerRun a layout ring s t ∧ writerChecked a layout ring s t log ∧
      ∀ u, writerRun a layout ring s u → t = u := by
  refine ⟨⟨q,job,?_⟩,⟨q,job,loaded,img,h.route⟩,?_⟩
  · exact reindexWriter (fun k x y hr => by cases k <;> exact hr) h.first
  · rintro u ⟨state,transfer,first⟩
    exact h.unique u (reindexWriter
      (rawWriterRuns (q' := state) (job' := transfer) img) first)

end Quic.StreamOut.X86_64
