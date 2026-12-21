import Expected.QuicPacketBuildX86FramesCall
import Proofs.QuicPacketBuildX86FramesUnique
import Proofs.QuicPacketBuildX86Launch
import Proofs.QuicPacketBuildFramePermissions
import Proofs.QuicPacketBuildFrameResult
import Proofs.QuicPacketBuildX86FramesSetup

namespace Quic.PacketBuild.X86_64
open X86
open Quic.Baseline Quic.PacketBuild.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {n : Nat}

open Quic.TPRead.Registered (readsImage)

variable {xs : List UInt8} {gap : Nat} {d : FrameMap os.profile}

structure AtFrames (a : Invocation os) (m : Bytes) (xs : List UInt8) (gap : Nat) (s : Cpu) : Prop
    extends Launched a m (frameSlots os.profile a.b (frameStart a.b xs gap) (kept a)) .frames s where
  arena : s.regs.rdi = a.b.arena
  request : s.regs.rsi = scratchAt os.profile a.b 0
  packet : s.regs.rdx = a.b.packet
  output : s.regs.rcx = a.b.output
  report : s.regs.r8 = scratchAt os.profile a.b 24
  head : HeaderWritten os.profile a.b (bytes a.initial.mem) (bytes s.mem)
    (frameSlots os.profile a.b (frameStart a.b xs gap) (kept a)) xs gap
  selected : Selected a.b (bytes a.initial.mem) xs gap

theorem AtFrames.room (h : AtFrames a m xs gap s) : payloadStart a.b ≤ 1184 :=
  h.selected.cursor ▸ (show frameStart a.b xs gap ≤ 1184 from h.head.fit)

theorem framesLocation (a : Invocation os) :
    a.b.entry + 511 = a.b.entry + BitVec.ofNat 64 (Call.frames.next os.profile) := by
  cases os <;> rfl

theorem framesLocated (e : Loaded l a) (z : FramesImage a d) :
    FramesOut.Registered.Located (a.calls (framesSite os.profile)) d.calls
      (frameBuf os.profile a.b (payloadStart a.b) (a.b.entry+511) d.targets) :=
  ⟨Call.frames.target e.located,resume_eq e .frames,z.target⟩

theorem AtFrames.linked (d : FrameMap os.profile) (h : AtFrames a m xs gap s) (e : Loaded l a) :
    FramesOut.Registered.callerBinding (a.calls (framesSite os.profile))
      (frameBuf os.profile a.b (payloadStart a.b) (a.b.entry+511) d.targets) s.mem.read
      (fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i)) := by
  have im : readsImage s.mem.read a.b.entry (fetchImage os.profile) := by
    rw [show fetchImage os.profile = x86Image by cases os <;> rfl]
    exact (h.frame.text e).wrapper
  apply framesLinked e.geometry e.incoming.1 e.located e.link im
  · intro v n hit i hi
    exact (e.executable _ (offset_in e.geometry.code hit hi)).1

theorem enterFrames (e : Loaded l a) (z : FramesImage a d) (h : BeforeFrames a s xs gap)
    (sel : Selected a.b (bytes a.initial.mem) xs gap) :
    let t := invoke a.b .frames s
    Path engine os.profile a.b [callEvent os.profile a.b .frames] s t ∧
      ∃ v, AtFrames a v xs gap t := by
  intro t
  obtain ⟨v,w,first,last,bank⟩ := h.head.data
  have dest : canonical (a.b.child Call.frames.kind) = true := by
    apply (z.executable _ _).2
    change (a.b.child .frames).toNat ≤ (a.b.child .frames).toNat ∧
      (a.b.child .frames).toNat < (a.b.child .frames).toNat + (FramesOut.Registered.fetchImage os.profile).length
    exact ⟨Nat.le_refl _,Nat.lt_add_of_pos_right (by cases os <;> decide)⟩
  obtain ⟨path,atCall⟩ := launch .frames e h.active bank dest
  exact ⟨path,_,atCall,h.arena,h.request,h.packet,h.output,h.report,
    ⟨h.head.fit,v,w,first,last,atCall.bank⟩,sel⟩

end Quic.PacketBuild.X86_64
