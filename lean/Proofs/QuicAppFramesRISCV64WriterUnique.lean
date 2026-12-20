import Proofs.QuicAppFramesWriterFirst
import Expected.QuicAppFramesRISCV64WriterRun
import Proofs.QuicAppFramesRISCV64Scheduler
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


variable {layout : WriterMap .linuxRV} {job job' : Stream} {q' : Quic.AppFrames.State} {t : RAMMachine}

private theorem rawRemove
    (loaded : StreamOut.RISCV64.Loaded (a.calls (writerSite .linuxRV)) (writerGuest a layout q job s))
    (x y : RAMMachine) :
    let g := writerGuest a layout q job s
    let off := (mappedBytes (StreamOut.RISCV64.mapping g s) g.b.request 8).toNat
    let state := {g with b := {g.b with streamOffset := off}}
    let c := StreamOut.RISCV64.removeContext state x
    let d := StreamOut.RISCV64.removeContext g x
    RangesRemove.RISCV64.Traced c (RangesRemove.RISCV64.callTrace c) x y ↔
      RangesRemove.RISCV64.Traced d (RangesRemove.RISCV64.callTrace d) x y := by
  intro g off state c d
  have eq : off = g.b.streamOffset := loaded.fields.offset
  have same : state = g := by unfold state;rw [eq]
  unfold c d
  rw [same]

theorem rawWriterRuns
    (loaded : StreamOut.RISCV64.Loaded (a.calls (writerSite .linuxRV)) (writerGuest a layout q job s))
    (img : StreamOut.RISCV64.Images (writerGuest a layout q job s) layout.lower ring)
    (k : StreamOut.Registered.Callee) (x y : RAMMachine)
    (run : (writerSteps (writerGuest a layout q' job' s) layout.lower ring).run k x y) :
    (StreamOut.RISCV64.children img).run k x y := by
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
    all_goals exact sub
  case remove => exact (rawRemove loaded x y).mp run
  all_goals exact run

theorem writerOccurrence
    (loaded : StreamOut.RISCV64.Loaded (a.calls (writerSite .linuxRV)) (writerGuest a layout q job s))
    (img : StreamOut.RISCV64.Images (writerGuest a layout q job s) layout.lower ring)
    {xs : List (StreamOut.Registered.Observation StreamOut.RISCV64.Log)}
    (h : StreamOut.RISCV64.Complete (writerGuest a layout q job s) img xs t) :
    let log := StreamOut.RISCV64.fullLog (writerGuest a layout q job s) ring xs
    writerRun a layout ring s t ∧ writerChecked a layout ring s t log ∧
      ∀ u, writerRun a layout ring s u → t = u := by
  intro log
  refine ⟨⟨q,job,?_⟩,⟨q,job,loaded,img,h.route⟩,?_⟩
  · exact reindexWriter (fun k x y hr => by
      cases k
      case remove => exact (rawRemove loaded x y).mpr hr
      all_goals exact hr) h.first
  · rintro u ⟨state,transfer,first⟩
    exact h.unique u (reindexWriter
      (rawWriterRuns (q' := state) (job' := transfer) loaded img) first)

end Quic.AppFrames.RISCV64
