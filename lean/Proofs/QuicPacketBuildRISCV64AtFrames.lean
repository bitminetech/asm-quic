import Expected.QuicPacketBuildRISCV64FramesCall
import Proofs.QuicPacketBuildRISCV64FramesUnique
import Proofs.QuicPacketBuildRISCV64Launch
import Proofs.QuicPacketBuildFramePermissions
import Proofs.QuicPacketBuildFrameResult
import Proofs.QuicPacketBuildRISCV64FramesSetup

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

variable {xs : List UInt8} {gap : Nat} {d : FrameMap .linuxRV}

structure AtFrames (a : Invocation) (m : Bytes) (xs : List UInt8) (gap : Nat) (s : RAMMachine) : Prop
    extends Launched a m (frameSlots .linuxRV a.b (frameStart a.b xs gap) (kept a)) .frames s where
  arena : HasWord s 10 (a.b.arena)
  request : HasWord s 11 (scratchAt .linuxRV a.b 0)
  packet : HasWord s 12 (a.b.packet)
  output : HasWord s 13 (a.b.output)
  report : HasWord s 14 (scratchAt .linuxRV a.b 24)
  head : HeaderWritten .linuxRV a.b (bytes a a.initial) (bytes a s)
    (frameSlots .linuxRV a.b (frameStart a.b xs gap) (kept a)) xs gap
  selected : Selected a.b (bytes a a.initial) xs gap

theorem AtFrames.room (h : AtFrames a m xs gap s) : payloadStart a.b ≤ 1184 :=
  h.selected.cursor ▸ (show frameStart a.b xs gap ≤ 1184 from h.head.fit)

theorem framesLocation (a : Invocation) :
    a.b.entry + 466 = a.b.entry + BitVec.ofNat 64 (Call.frames.next .linuxRV) := by
  rfl

theorem framesLocated (e : Loaded l a) (z : FramesImage a d) :
    FramesOut.Registered.Located (a.calls (framesSite .linuxRV)) d.calls
      (frameBuf .linuxRV a.b (payloadStart a.b) (a.b.entry+466) d.targets) :=
  ⟨Call.frames.target e.located,resume_eq e .frames,z.target⟩

theorem AtFrames.linked (d : FrameMap .linuxRV) (h : AtFrames a m xs gap s) (e : Loaded l a) :
    FramesOut.Registered.callerBinding (a.calls (framesSite .linuxRV))
      (frameBuf .linuxRV a.b (payloadStart a.b) (a.b.entry+466) d.targets) (mappedRead a.physical s)
      (fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i)) := by
  have im : readsImage (mappedRead a.physical s) a.b.entry (fetchImage .linuxRV) := by
    intro i hi
    have hit := e.geometry.site (d := i) hi
    have fixed := h.frame.platform.ram _ (e.protectedCode _ (.inl hit))
    rw [← e.wrapper i hi]
    unfold mappedRead
    erw [fixed];rfl
  apply framesLinked e.geometry e.incoming.1 e.located e.link im
  · intro v n hit i hi
    exact (e.executable _ (offset_in e.geometry.code hit hi))

theorem enterFrames (e : Loaded l a) (z : FramesImage a d) (h : BeforeFrames l a s xs gap)
    (sel : Selected a.b (bytes a a.initial) xs gap) :
    let t := callStep l.actualEntry (callOffset .frames) (a.b.child .frames) s
    Path engine .linuxRV a.b [callEvent a.b .frames] s t ∧
      ∃ v, AtFrames a v xs gap t := by
  intro t
  obtain ⟨v,w,first,last,bank⟩ := h.head.data
  obtain ⟨path,atCall⟩ := launch .frames e h.active bank z.aligned
  exact ⟨path,_,atCall,(show HasWord t 10 _ from h.arena.callKeep (by decide)),(show HasWord t 11 _ from h.request.callKeep (by decide)),(show HasWord t 12 _ from h.packet.callKeep (by decide)),(show HasWord t 13 _ from h.output.callKeep (by decide)),(show HasWord t 14 _ from h.report.callKeep (by decide)),
    ⟨h.head.fit,v,w,first,last,atCall.bank⟩,sel⟩

end Quic.PacketBuild.RISCV64
