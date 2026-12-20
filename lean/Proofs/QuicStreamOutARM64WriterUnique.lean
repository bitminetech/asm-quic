import Proofs.QuicStreamOutWriterFirst
import Expected.QuicStreamOutARM64WriterRun
import Proofs.QuicStreamFrameARM64Complete
import Proofs.QuicStreamOutARM64WriterGrant

namespace Quic.StreamOut.ARM64
open Quic.Baseline Quic.StreamOut.Registered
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

variable {q : Quic.StreamOut.State} {c : Control}


open Quic.StreamAdvance.ARM64 (MemoryFrame)
variable {layout : WriterMap os.profile} {job : Transfer} {m : Bytes}
    {slots : List (Nat × Address)}


variable {t : Arm64.State} {q' : Quic.StreamOut.State} {job' : Transfer}

theorem rawWriterRuns
    (img : StreamFrame.ARM64.Images (writerGuest a layout q job s) ring)
    (k : StreamFrame.Registered.Callee) (x y : Arm64.State)
    (run : (writerSteps (writerGuest a layout q' job' s) ring).run k x y) :
    (StreamFrame.ARM64.children img).run k x y := by
  cases k
  · cases os <;> exact run
  · exact run
  · exact run
  · exact run
  · exact run
  · exact run

theorem writerOccurrence
    (loaded : StreamFrame.ARM64.Loaded (a.calls (writerSite os.profile)) (writerGuest a layout q job s))
    (img : StreamFrame.ARM64.Images (writerGuest a layout q job s) ring)
    {log : WriterLog}
    (h : StreamFrame.ARM64.Complete (writerGuest a layout q job s) (StreamFrame.ARM64.children img) log t) :
    writerRun a layout ring s t ∧ writerChecked a layout ring s t log ∧
      ∀ u, writerRun a layout ring s u → t = u := by
  refine ⟨⟨q,job,?_⟩,⟨q,job,loaded,img,h.route⟩,?_⟩
  · exact reindexWriter (fun k x y hr => by cases k <;> exact hr) h.first
  · rintro u ⟨state,transfer,first⟩
    exact h.unique u (reindexWriter
      (rawWriterRuns (q' := state) (job' := transfer) img) first)

end Quic.StreamOut.ARM64
