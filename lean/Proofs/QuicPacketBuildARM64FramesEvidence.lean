import Proofs.QuicPacketBuildARM64FramesEntry
import Proofs.QuicPacketBuildFrameReply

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

open Quic.AppFrames.Registered (Views)
variable {xs : List UInt8} {gap : Nat} {d : FrameMap os.profile} {t : Arm64.State} {es : FramesLog}

def FramesObserved (a : Invocation os) (d : FrameMap os.profile) (es : FramesLog) :=
  ∃ m xs gap s t, AtFrames a m xs gap s ∧
    ∃ img : FramesOut.ARM64.Images (framesGuest a d s) d.app d.ring,
      FramesOut.ARM64.Complete img es t

theorem FramesObserved.bound (seen : FramesObserved a d es) :
    FramesOut.Registered.cost (FramesOut.ARM64.fullCharge os.profile) es ≤
      14300 + 32*a.b.slots.length + AppFrames.Registered.scanBudget a.b.q.arena a.b.slots := by
  obtain ⟨_,_,_,_,_,_,_,done⟩ := seen
  exact done.bound

structure FramesEvidence (a : Invocation os) (d : FrameMap os.profile) (s t : Arm64.State) : Prop where
  frame : FramesOut.ARM64.Framed (framesGuest a d s) t
  abi : FramesOut.ARM64.restores (framesGuest a d s) t
  reply : FrameReply os.profile a.b (a.b.entry+508) d.targets
    (bytes a.initial.mem) (bytes s.mem) (bytes t.mem)

theorem AtFrames.run (h : AtFrames a m xs gap s) (e : Loaded l a) (z : FramesImage a d) :
    ∃ es t, Route engine os.profile a.b (framesChildren a d) [.nested .frames es] s t ∧
      FramesObserved a d es ∧ FramesEvidence a d s t := by
  have entry := h.entry e z
  obtain ⟨img,link⟩ := z.nested s (h.head.keep e.geometry) entry
  obtain ⟨es,t,done⟩ := FramesOut.ARM64.singleRun entry img
  obtain ⟨raw,checked,unique⟩ := framesOccurrence entry link done
  have eq := h.head.frameResult (r := a.b.entry+508) (targets := d.targets)
    e.geometry h.selected entry.geometry
    (fun _ fit => Quic.TPWrite.ARM64.read_word _ _ fit) e.ownership
  refine ⟨es,t,?_,⟨m,xs,gap,s,t,h,img,done⟩,done.done.frame,done.done.abi,
    entry.geometry,eq.delivery done.done.delivered,done.done.keep⟩
  exact Route.call .frames (Call.frames.present os.profile) (congrArg some h.pc)
    ⟨rfl,raw⟩ ⟨rfl,checked⟩ (fun u hu => unique u hu.2)

theorem AtFrames.saved (h : AtFrames a m xs gap s) (e : Loaded l a)
    (done : FramesEvidence a d s t) :
    Installed os.profile a.b (bytes t.mem) (bytes t.mem) (kept a) := by
  have free : frameFree os.profile (kept a) := by
    cases os <;> simp [frameFree,kept,dataSlots,saved,sharedOffset,Quic.HeapAlloc.ARM64.OS.profile]
  exact done.reply.saved e.geometry h.bank.drop.drop.drop free

end Quic.PacketBuild.ARM64
