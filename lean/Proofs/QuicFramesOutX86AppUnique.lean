import Expected.QuicFramesOutX86AppCall
import Proofs.QuicFramesOutAppFirst
import Proofs.QuicFramesOutX86AppRun
import Proofs.QuicAppFramesX86Paired

noncomputable section
namespace Quic.FramesOut.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.TPRead.Registered (readsImage)



set_option maxRecDepth 30000
set_option maxHeartbeats 1800000

variable {os : OS} {a : Invocation os} {s t : Cpu} {d : AppMap os.profile}
  {q q' : Quic.FramesOut.State}

private theorem extentChange {base ret : Address} {x y : StreamRead.X86_64.State}
    {es : List StreamRead.Access} (n : Nat) (h : StreamRead.X86_64.Steps base ret x es y) :
    StreamRead.X86_64.Steps base ret { x with dstExtent := n } es { y with dstExtent := n } := by
  induction h with
  | returned u pc live => exact .returned _ pc live
  | step ne live fetch exec _ ih => exact .step ne live fetch exec ih

theorem appRaw (img : AppFrames.X86_64.Images (appGuest a d q s) d.writer d.ring)
    (k : AppFrames.Registered.Callee) (x y : Cpu)
    (run : (appSteps (appGuest a d q' s) d).run k x y) :
    (AppFrames.X86_64.children img).run k x y := by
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
      case payload =>
        obtain ⟨es,path⟩ := sub
        let guest := AppFrames.X86_64.writerGuest (appGuest a d q s) d.writer st job x
        let b := StreamOut.Registered.writer guest.b guest.calls d.writer.lower state transfer
        exact ⟨es,extentChange (b.q.start + b.q.room) path⟩
      all_goals cases os <;> exact sub
    all_goals cases os <;> exact sub
  all_goals cases os <;> exact run

theorem appOccurrence
    (entry : AppFrames.X86_64.Loaded (a.calls (appSite os.profile)) (appGuest a d q s))
    {img : AppFrames.X86_64.Images (appGuest a d q s) d.writer d.ring}
    {xs : List (AppFrames.Registered.Observation AppFrames.X86_64.StreamLog)}
    (h : AppFrames.X86_64.Complete (appGuest a d q s) img xs t) :
    let log := AppFrames.X86_64.fullLog (appGuest a d q s) d.ring xs
    appRun a d s t ∧ appChecked a d s t log ∧ ∀ u, appRun a d s u → t = u := by
  intro log
  refine ⟨⟨q,?_⟩,⟨q,entry,img,h.route,h.bound⟩,?_⟩
  · exact reindexApplication rfl rfl rfl (fun k x y hr => by cases k <;> exact hr) h.first
  · rintro u ⟨other,first⟩
    exact h.unique u (reindexApplication (left := (appGuest a d other s).b) rfl rfl rfl (appRaw (q' := other) img) first)

end Quic.FramesOut.X86_64
