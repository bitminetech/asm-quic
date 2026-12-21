import Expected.QuicPacketBuildX86FramesCall
import Proofs.QuicPacketBuildFrameFirst
import Proofs.QuicFramesOutX86Complete

noncomputable section
namespace Quic.PacketBuild.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered
open Quic.TPRead.Registered (readsImage)


set_option maxHeartbeats 2000000
set_option maxRecDepth 40000

variable {os : OS} {a : Invocation os} {s t : Cpu} {d : FrameMap os.profile}

theorem framesRaw {u : FramesOut.X86_64.Invocation os} (img : FramesOut.X86_64.Images u d.app d.ring)
    (link : img.ack.calls = d.ack)
    (k : FramesOut.Registered.Callee) (x y : Cpu) :
    (framesSteps u d).run k x y ↔ (FramesOut.X86_64.children img).run k x y := by
  cases k
  case ack =>
    constructor
    · intro run
      exact ackFirst (c := AckFrame.X86_64.children (FramesOut.X86_64.ackInvocation u d.ack x))
        (fun _ _ _ h => h) run
    · intro run
      exact ackFirst (c := AckFrame.X86_64.children (FramesOut.X86_64.ackInvocation u img.ack.calls x))
        (fun _ _ _ h => h) run
  all_goals rfl

theorem framesOccurrence
    (entry : FramesOut.X86_64.Loaded (a.calls (framesSite os.profile)) (framesGuest a d s))
    {img : FramesOut.X86_64.Images (framesGuest a d s) d.app d.ring}
    {es : FramesLog} (link : img.ack.calls = d.ack)
    (h : FramesOut.X86_64.Complete img es t) :
    framesRun a d s t ∧ framesChecked a d s t es ∧ ∀ u, framesRun a d s u → t = u := by
  refine ⟨?_,⟨entry,img,link,h.done.route,h.bound⟩,?_⟩
  · exact framesFirst (fun k x y => (framesRaw img link k x y).mpr) h.done.first
  · intro u run
    exact h.done.unique u (framesFirst (fun k x y => (framesRaw img link k x y).mp) run)

end Quic.PacketBuild.X86_64
