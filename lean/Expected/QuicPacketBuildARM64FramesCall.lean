import Expected.QuicPacketBuildARM64Platform
import Expected.QuicPacketBuildFrameStart
import Expected.QuicFramesOutARM64Log

noncomputable section
namespace Quic.PacketBuild.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered
open Quic.TPRead.Registered (readsImage)


def framesGuest {os : OS} (a : Invocation os) (d : FrameMap os.profile)
    (s : Arm64.State) : FramesOut.ARM64.Invocation os :=
  ⟨s,a.calls (framesSite os.profile),d.calls,frameBuf os.profile a.b (payloadStart a.b) (a.b.entry+508) d.targets,
    a.publicHeader,a.payloadLoan⟩

structure FramesImage {os : OS} (a : Invocation os) (d : FrameMap os.profile) where
  text : FramesText os.profile a.b d.targets
  link : FramesOut.Registered.Resolved (a.calls (framesSite os.profile)) d.calls
  target : ∀ i, d.targets (FramesOut.Registered.callSite i).kind = (d.calls i).actualEntry
  executable : ∀ v n, inside (framesText os.profile a.b) v n → a.initial.mem.canExec v n = true
  image : ∀ m : Memory, (∀ v, (framesText os.profile a.b).Contains v → m.read8 v = a.initial.mem.read8 v) →
    (∀ v, m.perm v = a.initial.mem.perm v) →
    FramesOut.ARM64.HasImage (a.b.child .frames) m ∧
      readsImage m.read8 (a.b.child .frames) (FramesOut.Registered.fetchImage os.profile)
  nested : ∀ s, (∀ v : Quic.Baseline.Address, untouched os.profile a.b v →
      (bytes s.mem) v.toNat = (bytes a.initial.mem) v.toNat) →
    FramesOut.ARM64.Loaded (a.calls (framesSite os.profile)) (framesGuest a d s) →
    { img : FramesOut.ARM64.Images (framesGuest a d s) d.app d.ring // img.ack.calls = d.ack }

abbrev FramesLog := List (FramesOut.Registered.Observation FramesOut.ARM64.FullLog)

def framesSteps {os : OS} (u : FramesOut.ARM64.Invocation os) (d : FrameMap os.profile) :=
  let out := FramesOut.ARM64.appChildren u d.app (FramesOut.ARM64.spaceChildren u FramesOut.ARM64.noChildren)
  let body := FramesOut.ARM64.lengthChildren u (FramesOut.ARM64.copyChildren u
    (FramesOut.ARM64.recordChildren u (FramesOut.ARM64.markChildren u out)))
  let data := FramesOut.ARM64.gateChildren u d.ring
    (FramesOut.ARM64.varintChildren u body)
  FramesOut.ARM64.pendingChildren u (FramesOut.Registered.withAck (α := FramesOut.ARM64.AckLog) data
    (fun s t =>
      let c := FramesOut.ARM64.ackInvocation u d.ack s
      AckFrame.Registered.First AckFrame.ARM64.engine os.profile c.b
        (AckFrame.ARM64.children c) s t)
    (fun _ _ _ => False))

def framesRun {os : OS} (a : Invocation os) (d : FrameMap os.profile) (s t : Arm64.State) :=
  let u := framesGuest a d s
  FramesOut.Registered.First FramesOut.ARM64.engine os.profile u.b (framesSteps u d) s t

def framesChecked {os : OS} (a : Invocation os) (d : FrameMap os.profile) (s t : Arm64.State) (es : FramesLog) :=
  let u := framesGuest a d s
  FramesOut.ARM64.Loaded (a.calls (framesSite os.profile)) u ∧
    ∃ img : FramesOut.ARM64.Images u d.app d.ring, img.ack.calls = d.ack ∧
      FramesOut.Registered.Route FramesOut.ARM64.engine os.profile u.b (FramesOut.ARM64.children img) es s t ∧
      FramesOut.Registered.cost (FramesOut.ARM64.fullCharge os.profile) es ≤ FramesOut.Registered.budget u.b

def framesChildren {os : OS} (a : Invocation os) (d : FrameMap os.profile) : Children Arm64.State where
  Log := FramesLog
  run k s t := k = .frames ∧ framesRun a d s t
  witness k s t es := k = .frames ∧ framesChecked a d s t es

end Quic.PacketBuild.ARM64
