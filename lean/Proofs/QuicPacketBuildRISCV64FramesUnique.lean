import Expected.QuicPacketBuildRISCV64FramesCall
import Proofs.QuicPacketBuildFrameFirst
import Proofs.QuicFramesOutRISCV64Complete

noncomputable section
namespace Quic.PacketBuild.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered
open Quic.TPRead.Registered (readsImage)

open Quic.RISCV64.WordRAM

set_option maxHeartbeats 2000000
set_option maxRecDepth 40000

variable {a : Invocation} {s t : RAMMachine} {d : FrameMap .linuxRV}

theorem framesRaw {u : FramesOut.RISCV64.Invocation} (img : FramesOut.RISCV64.Images u d.app d.ring)
    (link : img.ack.calls = d.ack)
    (k : FramesOut.Registered.Callee) (x y : RAMMachine) :
    (framesSteps u d).run k x y ↔ (FramesOut.RISCV64.children img).run k x y := by
  cases k
  case ack =>
    constructor
    · intro run
      exact ackFirst (c := rawAckSteps (FramesOut.RISCV64.ackInvocation u d.ack u.initial u.footprint))
        (fun _ _ _ h => h) run
    · intro run
      exact ackFirst (c := AckFrame.RISCV64.children (FramesOut.RISCV64.ackInvocation u img.ack.calls u.initial u.footprint) img.ack.env)
        (fun _ _ _ h => h) run
  all_goals rfl

theorem framesOccurrence
    (entry : FramesOut.RISCV64.Loaded (a.calls (framesSite .linuxRV)) (framesGuest a d s))
    {img : FramesOut.RISCV64.Images (framesGuest a d s) d.app d.ring}
    {es : FramesLog} (link : img.ack.calls = d.ack)
    (h : FramesOut.RISCV64.Complete img es t) :
    framesRun a d s t ∧ framesChecked a d s t es ∧ ∀ u, framesRun a d s u → t = u := by
  refine ⟨?_,⟨entry,img,link,h.done.route,h.bound⟩,?_⟩
  · exact framesFirst (fun k x y => (framesRaw img link k x y).mpr) h.done.first
  · intro u run
    exact h.done.unique u (framesFirst (fun k x y => (framesRaw img link k x y).mp) run)

end Quic.PacketBuild.RISCV64
