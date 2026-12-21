import Expected.QuicPacketBuildX86Platform
import Expected.QuicPacketBuildFrameStart
import Expected.QuicFramesOutX86Log

noncomputable section
namespace Quic.PacketBuild.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered
open Quic.TPRead.Registered (readsImage)


def framesGuest {os : OS} (a : Invocation os) (d : FrameMap os.profile)
    (s : Cpu) : FramesOut.X86_64.Invocation os :=
  ⟨s,a.calls (framesSite os.profile),d.calls,frameBuf os.profile a.b (payloadStart a.b) (a.b.entry+511) d.targets,
    a.publicHeader,a.payloadLoan,a.readable,a.writable,a.executable⟩

structure FramesImage {os : OS} (a : Invocation os) (d : FrameMap os.profile) where
  text : FramesText os.profile a.b d.targets
  link : FramesOut.Registered.Resolved (a.calls (framesSite os.profile)) d.calls
  target : ∀ i, d.targets (FramesOut.Registered.callSite i).kind = (d.calls i).actualEntry
  executable : ∀ v, (framesText os.profile a.b).Contains v → a.executable v ∧ canonical v = true
  image : readsImage a.initial.mem.read (a.b.child .frames) FramesOut.Registered.x86Image
  nested : ∀ s, (∀ v : Quic.Baseline.Address, untouched os.profile a.b v →
      (bytes s.mem) v.toNat = (bytes a.initial.mem) v.toNat) →
    FramesOut.X86_64.Loaded (a.calls (framesSite os.profile)) (framesGuest a d s) →
    { img : FramesOut.X86_64.Images (framesGuest a d s) d.app d.ring // img.ack.calls = d.ack }

abbrev FramesLog := List (FramesOut.Registered.Observation FramesOut.X86_64.FullLog)

def framesSteps {os : OS} (u : FramesOut.X86_64.Invocation os) (d : FrameMap os.profile) :=
  let out := FramesOut.X86_64.appChildren u d.app (FramesOut.X86_64.spaceChildren u FramesOut.X86_64.noChildren)
  let body := FramesOut.X86_64.lengthChildren u (FramesOut.X86_64.copyChildren u
    (FramesOut.X86_64.recordChildren u (FramesOut.X86_64.markChildren u out)))
  let data := FramesOut.X86_64.gateChildren u d.ring
    (FramesOut.X86_64.varintChildren u body)
  FramesOut.X86_64.pendingChildren u (FramesOut.Registered.withAck (α := FramesOut.X86_64.AckLog) data
    (fun s t =>
      let c := FramesOut.X86_64.ackInvocation u d.ack s
      AckFrame.Registered.First AckFrame.X86_64.engine os.profile c.b
        (AckFrame.X86_64.children c) s t)
    (fun _ _ _ => False))

def framesRun {os : OS} (a : Invocation os) (d : FrameMap os.profile) (s t : Cpu) :=
  let u := framesGuest a d s
  FramesOut.Registered.First FramesOut.X86_64.engine os.profile u.b (framesSteps u d) s t

def framesChecked {os : OS} (a : Invocation os) (d : FrameMap os.profile) (s t : Cpu) (es : FramesLog) :=
  let u := framesGuest a d s
  FramesOut.X86_64.Loaded (a.calls (framesSite os.profile)) u ∧
    ∃ img : FramesOut.X86_64.Images u d.app d.ring, img.ack.calls = d.ack ∧
      FramesOut.Registered.Route FramesOut.X86_64.engine os.profile u.b (FramesOut.X86_64.children img) es s t ∧
      FramesOut.Registered.cost (FramesOut.X86_64.fullCharge os.profile) es ≤ FramesOut.Registered.budget u.b

def framesChildren {os : OS} (a : Invocation os) (d : FrameMap os.profile) : Children Cpu where
  Log := FramesLog
  run k s t := k = .frames ∧ framesRun a d s t
  witness k s t es := k = .frames ∧ framesChecked a d s t es

end Quic.PacketBuild.X86_64
