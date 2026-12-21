import Proofs.QuicPacketBuildRISCV64FramesEntry
import Proofs.QuicPacketBuildFrameReply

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

open Quic.AppFrames.Registered (Views)
variable {xs : List UInt8} {gap : Nat} {d : FrameMap .linuxRV} {t : RAMMachine} {es : FramesLog}

def FramesObserved (a : Invocation) (d : FrameMap .linuxRV) (es : FramesLog) :=
  ∃ m xs gap s t, AtFrames a m xs gap s ∧
    ∃ img : FramesOut.RISCV64.Images (framesGuest a d s) d.app d.ring,
      FramesOut.RISCV64.Complete img es t

theorem FramesObserved.bound (seen : FramesObserved a d es) :
    FramesOut.Registered.cost (FramesOut.RISCV64.fullCharge .linuxRV) es ≤
      14300 + 32*a.b.slots.length + AppFrames.Registered.scanBudget a.b.q.arena a.b.slots := by
  obtain ⟨_,_,_,_,_,_,_,done⟩ := seen
  exact done.bound

structure FramesEvidence (a : Invocation) (d : FrameMap .linuxRV) (s t : RAMMachine) : Prop where
  abi : FramesOut.RISCV64.restores (framesGuest a d s) t
  reply : FrameReply .linuxRV a.b (a.b.entry+466) d.targets
    (bytes a a.initial) (bytes a s) (bytes a t)

theorem AtFrames.run (h : AtFrames a m xs gap s) (e : Loaded l a) (z : FramesImage a d) :
    ∃ es t, Route engine .linuxRV a.b (framesChildren a d) [.nested .frames es] s t ∧
      FramesObserved a d es ∧ FramesEvidence a d s t := by
  have entry := h.entry e z
  obtain ⟨img,link⟩ := z.nested s (h.head.keep e.geometry) entry
  obtain ⟨es,t,done⟩ := FramesOut.RISCV64.singleRun entry img
  obtain ⟨raw,checked,unique⟩ := framesOccurrence entry link done
  have eq := h.head.frameResult (r := a.b.entry+466) (targets := d.targets)
    e.geometry h.selected entry.geometry
    (fun _ fit => mappedWord fit rfl) e.ownership
  refine ⟨es,t,?_,⟨m,xs,gap,s,t,h,img,done⟩,done.done.abi,
    entry.geometry,eq.delivery done.done.delivered,done.done.keep⟩
  exact Route.call .frames (Call.frames.present .linuxRV) h.pc
    ⟨rfl,raw⟩ ⟨rfl,checked⟩ (fun u hu => unique u hu.2)

theorem AtFrames.saved (h : AtFrames a m xs gap s) (e : Loaded l a)
    (done : FramesEvidence a d s t) :
    Installed .linuxRV a.b (bytes a t) (bytes a t) (kept a) := by
  have free : frameFree .linuxRV (kept a) := by
    simp [frameFree,kept,dataSlots,Quic.PacketBuild.RISCV64.saved,sharedOffset]
  exact done.reply.saved e.geometry h.bank.drop.drop.drop free

end Quic.PacketBuild.RISCV64
