import Proofs.QuicStreamOutWriterFirst
import Expected.QuicStreamOutRISCV64WriterRun
import Proofs.QuicStreamFrameRISCV64Complete
import Proofs.QuicStreamOutRISCV64WriterGrant

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamOut.Registered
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

variable {q : Quic.StreamOut.State} {c : Control}


variable {layout : WriterMap .linuxRV} {job : Transfer} {m : Bytes}
    {slots : List (Nat × Address)}


variable {t : RAMMachine} {q' : Quic.StreamOut.State} {job' : Transfer}

theorem rawWriterRuns
    (img : StreamFrame.RISCV64.Images (writerGuest a layout q job s) ring)
    (k : StreamFrame.Registered.Callee) (x y : RAMMachine)
    (run : (writerSteps (writerGuest a layout q' job' s) ring).run k x y) :
    (StreamFrame.RISCV64.children img).run k x y := by
  cases k
  · exact run
  · exact run
  · exact run
  · exact run
  · exact run
  · exact run

theorem writerOccurrence
    (loaded : StreamFrame.RISCV64.Loaded (a.calls (writerSite .linuxRV)) (writerGuest a layout q job s))
    (img : StreamFrame.RISCV64.Images (writerGuest a layout q job s) ring)
    {log : WriterLog}
    (h : StreamFrame.RISCV64.Complete (writerGuest a layout q job s) (StreamFrame.RISCV64.children img) log t) :
    writerRun a layout ring s t ∧ writerChecked a layout ring s t log ∧
      ∀ u, writerRun a layout ring s u → t = u := by
  refine ⟨⟨q,job,?_⟩,⟨q,job,loaded,img,h.route⟩,?_⟩
  · exact reindexWriter (fun k x y hr => by cases k <;> exact hr) h.first
  · rintro u ⟨state,transfer,first⟩
    exact h.unique u (reindexWriter
      (rawWriterRuns (q' := state) (job' := transfer) img) first)

end Quic.StreamOut.RISCV64
