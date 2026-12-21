import Expected.QuicPacketBuildRISCV64Platform
import Expected.QuicPacketBuildFrameStart
import Expected.QuicFramesOutRISCV64Log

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

def framesFoot (a : Invocation) (i : Nat) :=
  a.footprint i ∨ ∃ v, (Region.mk (scratchAt .linuxRV a.b 0) 24).Contains v ∧
    (a.physical v).toNat = i

def framesGuest (a : Invocation) (d : FrameMap .linuxRV)
    (s : RAMMachine) : FramesOut.RISCV64.Invocation :=
  ⟨s,a.calls (framesSite .linuxRV),d.calls,frameBuf .linuxRV a.b (payloadStart a.b) (a.b.entry+466) d.targets,
    a.publicHeader,a.payloadLoan,a.physical,a.executable,a.readable,framesFoot a⟩

structure FramesImage (a : Invocation) (d : FrameMap .linuxRV) where
  text : FramesText .linuxRV a.b d.targets
  link : FramesOut.Registered.Resolved (a.calls (framesSite .linuxRV)) d.calls
  target : ∀ i, d.targets (FramesOut.Registered.callSite i).kind = (d.calls i).actualEntry
  aligned : (a.b.child .frames).toNat % 4 = 0
  executable : ∀ v, (framesText .linuxRV a.b).Contains v → a.executable v
  wrapper : readsImage (mappedRead a.physical a.initial) (a.b.child .frames)
    (FramesOut.Registered.fetchImage .linuxRV)
  fixed : ∀ v, (framesText .linuxRV a.b).Contains v → a.footprint (a.physical v).toNat
  fetch : ∀ s, PlatformFrame a s → ∀ off ∈ FramesOut.Registered.rvSites,
    InitialFetchGranules (mapping a s) s (a.b.child .frames + BitVec.ofNat 64 off)
      (FramesOut.RISCV64.halfword off) (FramesOut.RISCV64.halfword (off + 2))
  nested : ∀ s, (∀ v : Quic.Baseline.Address, untouched .linuxRV a.b v →
      (mappedBytesView a.physical s) v.toNat = (mappedBytesView a.physical a.initial) v.toNat) →
    FramesOut.RISCV64.Loaded (a.calls (framesSite .linuxRV)) (framesGuest a d s) →
    { img : FramesOut.RISCV64.Images (framesGuest a d s) d.app d.ring // img.ack.calls = d.ack }

def rawPutContext (a : AckFrame.RISCV64.Invocation) (s : RAMMachine)
    (status : BitVec 64) (mode : SATPMode) : Vput.RISCV64.EntryContext where
  mapping := AckFrame.RISCV64.mapping a s
  footprint := a.footprint
  scope := AckFrame.RISCV64.putScope a.b
  initial := s
  base := a.b.child .put
  input := a.b.work .linuxRV
  capacity := a.b.work .linuxRV + 8
  output := a.b.work .linuxRV + 16
  physical := a.physical (a.b.work .linuxRV + 16)
  stack := a.b.childSP .linuxRV
  target := reg s .x1
  upper := 0x0001
  status := status
  mode := mode

def rawAckSteps (a : AckFrame.RISCV64.Invocation) : AckFrame.Registered.Children RAMMachine where
  Log := AckFrame.RISCV64.CallLog
  run _ s t := ∃ status mode es, Vput.RISCV64.final (rawPutContext a s status mode) = .ok (some es) t
  witness _ _ _ _ := False

abbrev FramesLog := List (FramesOut.Registered.Observation FramesOut.RISCV64.FullLog)

def framesSteps (u : FramesOut.RISCV64.Invocation) (d : FrameMap .linuxRV) :=
  let out := FramesOut.RISCV64.appChildren u d.app (FramesOut.RISCV64.spaceChildren u FramesOut.RISCV64.noChildren)
  let body := FramesOut.RISCV64.lengthChildren u (FramesOut.RISCV64.copyChildren u
    (FramesOut.RISCV64.recordChildren u (FramesOut.RISCV64.markChildren u out)))
  let data := FramesOut.RISCV64.gateChildren u d.ring
    (FramesOut.Registered.withVarint (α := FramesOut.RISCV64.PutLog) body (FramesOut.RISCV64.putRun u) (fun _ _ _ => False))
  FramesOut.RISCV64.pendingChildren u (FramesOut.Registered.withAck (α := FramesOut.RISCV64.AckLog) data
    (fun s t =>
      let c := FramesOut.RISCV64.ackInvocation u d.ack s (FramesOut.RISCV64.ackFootprint u)
      AckFrame.Registered.First AckFrame.RISCV64.engine .linuxRV c.b
        (rawAckSteps (FramesOut.RISCV64.ackInvocation u d.ack u.initial u.footprint)) s t)
    (fun _ _ _ => False))

def framesRun (a : Invocation) (d : FrameMap .linuxRV) (s t : RAMMachine) :=
  let u := framesGuest a d s
  FramesOut.Registered.First FramesOut.RISCV64.engine .linuxRV u.b (framesSteps u d) s t

def framesChecked (a : Invocation) (d : FrameMap .linuxRV) (s t : RAMMachine) (es : FramesLog) :=
  let u := framesGuest a d s
  FramesOut.RISCV64.Loaded (a.calls (framesSite .linuxRV)) u ∧
    ∃ img : FramesOut.RISCV64.Images u d.app d.ring, img.ack.calls = d.ack ∧
      FramesOut.Registered.Route FramesOut.RISCV64.engine .linuxRV u.b (FramesOut.RISCV64.children img) es s t ∧
      FramesOut.Registered.cost (FramesOut.RISCV64.fullCharge .linuxRV) es ≤ FramesOut.Registered.budget u.b

def framesChildren (a : Invocation) (d : FrameMap .linuxRV) : Children RAMMachine where
  Log := FramesLog
  run k s t := k = .frames ∧ framesRun a d s t
  witness k s t es := k = .frames ∧ framesChecked a d s t es

end Quic.PacketBuild.RISCV64
