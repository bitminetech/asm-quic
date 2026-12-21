import Expected.QuicPacketBuildARM64FramesCall
import Proofs.QuicPacketBuildARM64FramesUnique
import Proofs.QuicPacketBuildARM64Launch
import Proofs.QuicPacketBuildFramePermissions
import Proofs.QuicPacketBuildFrameResult
import Proofs.QuicPacketBuildARM64FramesSetup

namespace Quic.PacketBuild.ARM64
open Quic.Baseline Quic.PacketBuild.Registered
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
variable {m : Bytes}

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

variable {xs : List UInt8} {gap : Nat} {d : FrameMap os.profile}

structure AtFrames (a : Invocation os) (m : Bytes) (xs : List UInt8) (gap : Nat) (s : Arm64.State) : Prop
    extends Launched a m (frameSlots os.profile a.b (frameStart a.b xs gap) (kept a)) .frames s where
  arena : reg s 0 = a.b.arena
  request : reg s 1 = scratchAt os.profile a.b 0
  packet : reg s 2 = a.b.packet
  output : reg s 3 = a.b.output
  report : reg s 4 = scratchAt os.profile a.b 24
  head : HeaderWritten os.profile a.b (bytes a.initial.mem) (bytes s.mem)
    (frameSlots os.profile a.b (frameStart a.b xs gap) (kept a)) xs gap
  selected : Selected a.b (bytes a.initial.mem) xs gap

theorem AtFrames.room (h : AtFrames a m xs gap s) : payloadStart a.b ≤ 1184 :=
  h.selected.cursor ▸ (show frameStart a.b xs gap ≤ 1184 from h.head.fit)

theorem framesLocation (a : Invocation os) :
    a.b.entry + 508 = a.b.entry + BitVec.ofNat 64 (Call.frames.next os.profile) := by
  cases os <;> rfl

theorem framesLocated (e : Loaded l a) (z : FramesImage a d) :
    FramesOut.Registered.Located (a.calls (framesSite os.profile)) d.calls
      (frameBuf os.profile a.b (payloadStart a.b) (a.b.entry+508) d.targets) :=
  ⟨Call.frames.target e.located,resume_eq e .frames,z.target⟩

theorem AtFrames.linked (d : FrameMap os.profile) (h : AtFrames a m xs gap s) (e : Loaded l a) :
    FramesOut.Registered.callerBinding (a.calls (framesSite os.profile))
      (frameBuf os.profile a.b (payloadStart a.b) (a.b.entry+508) d.targets) s.mem.read8
      (fun v n => s.mem.canExec v n = true) := by
  have im : readsImage s.mem.read8 a.b.entry (fetchImage os.profile) := by
    exact (h.frame.text e).linked
  apply framesLinked e.geometry e.incoming.1 e.located e.link im
  · intro v n hit
    exact (Quic.StreamAdvance.ARM64.MemoryFrame.executable h.frame _ _).trans (e.executable _ _ hit)

theorem enterFrames (e : Loaded l a) (z : FramesImage a d) (h : BeforeFrames a s xs gap)
    (sel : Selected a.b (bytes a.initial.mem) xs gap) :
    let t := invoke a.b .frames s
    Path engine os.profile a.b [callEvent a.b .frames] s t ∧
      ∃ v, AtFrames a v xs gap t := by
  intro t
  obtain ⟨v,w,first,last,bank⟩ := h.head.data
  obtain ⟨path,atCall⟩ := launch .frames e h.active bank
  exact ⟨path,_,atCall,h.arena,h.request,h.packet,h.output,h.report,
    ⟨h.head.fit,v,w,first,last,atCall.bank⟩,sel⟩

end Quic.PacketBuild.ARM64
