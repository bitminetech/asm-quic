import Expected.QuicFramesOutRISCV64AppCall
import Proofs.QuicFramesOutAppFirst
import Proofs.QuicFramesOutRISCV64AppRun
import Proofs.QuicAppFramesRISCV64Paired

noncomputable section
namespace Quic.FramesOut.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.TPRead.Registered (readsImage)

open Quic.RISCV64.WordRAM


set_option maxRecDepth 30000
set_option maxHeartbeats 1800000

variable {a : Invocation} {s t : RAMMachine} {d : AppMap .linuxRV}
  {q q' : Quic.FramesOut.State}

theorem appRaw (img : AppFrames.RISCV64.Images (appGuest a d q s) d.writer d.ring)
    (k : AppFrames.Registered.Callee) (x y : RAMMachine)
    (run : (appSteps (appGuest a d q' s) d).run k x y) :
    (AppFrames.RISCV64.children img).run k x y := by
  cases k
  case stream =>
    obtain ⟨eq,st,job,first⟩ := run
    refine ⟨eq,st,job,?_⟩
    refine reindexStream ?_ ?_ ?_ ?_ first
    · rfl
    · rfl
    · rfl
    intro kind u v sub
    cases kind
    case frame =>
      obtain ⟨eq,state,transfer,first⟩ := sub
      refine ⟨eq,state,transfer,?_⟩
      refine AppFrames.Registered.changeWriterLayout ?_ ?_ ?_ ?_ first
      · rfl
      · rfl
      · rfl
      intro kind u v sub
      cases kind
      all_goals exact sub
    all_goals exact sub
  all_goals exact run

theorem appOccurrence
    (entry : AppFrames.RISCV64.Loaded (a.calls (appSite .linuxRV)) (appGuest a d q s))
    {img : AppFrames.RISCV64.Images (appGuest a d q s) d.writer d.ring}
    {xs : List (AppFrames.Registered.Observation AppFrames.RISCV64.StreamLog)}
    (h : AppFrames.RISCV64.Complete (appGuest a d q s) img xs t) :
    let log := AppFrames.RISCV64.fullLog (appGuest a d q s) d.ring xs
    appRun a d s t ∧ appChecked a d s t log ∧ ∀ u, appRun a d s u → t = u := by
  intro log
  refine ⟨⟨q,?_⟩,⟨q,entry,img,h.route,h.bound⟩,?_⟩
  · exact reindexApplication rfl rfl rfl (fun k x y hr => by cases k <;> exact hr) h.first
  · rintro u ⟨other,first⟩
    exact h.unique u (reindexApplication (left := (appGuest a d other s).b) rfl rfl rfl (appRaw (q' := other) img) first)

end Quic.FramesOut.RISCV64
