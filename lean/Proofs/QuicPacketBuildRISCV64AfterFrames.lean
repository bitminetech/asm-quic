import Proofs.QuicPacketBuildRISCV64FramesPair
import Proofs.QuicPacketBuildRISCV64CommitSites
import Proofs.QuicPacketBuildReported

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

structure AfterFrames (l : Load .linuxRV) (a : Invocation) (t : RAMMachine) : Prop where
  active : Active l a t 466 a.b.cursor
  sprec : HasWord t 24 a.b.sprec
  reply : Reported .linuxRV a.b (bytes a a.initial) (bytes a t) (kept a)

structure AtReturn (l : Load .linuxRV) (a : Invocation) (t : RAMMachine) : Prop where
  active : Active l a t 486 a.b.cursor
  sent : Published .linuxRV a.b (bytes a a.initial) (bytes a t) (kept a)

theorem Positioned.blocked (e : Loaded l a) (h : Positioned l a s 486)
    (init : a.b.space = 0) (bad : retryBudget a.b < retryCount a.b) : AtReturn l a s :=
  ⟨h.active,h.placed.finishBlocked e.geometry init bad e.fields
    (fun _ fit => mappedWord fit rfl) (fun _ mem => mem)⟩

theorem framesInvoke (e : Loaded l a) (z : FramesImage a d) (h : BeforeFrames l a s xs gap)
    (sel : Selected a.b (bytes a a.initial) xs gap) :
    ∃ es t, Route engine .linuxRV a.b (framesChildren a d)
      ([callEvent a.b .frames].map Observation.step ++ [.nested .frames es]) s t ∧
      FramesObserved a d es ∧ AfterFrames l a t := by
  obtain ⟨path,v,entry⟩ := enterFrames e z h sel
  obtain ⟨events,t,run,seen,done⟩ := entry.run e z
  obtain ⟨back,sprec⟩ := framesBack h.active e h.sprec entry done
  have data := done.reply.data e.geometry entry.head sel e.fields (fun _ fit => mappedWord fit rfl)
  exact ⟨events,t,.append (.block path (callScope e .frames)) run,seen,back,sprec,
    data,done.reply.fixed e.geometry entry.head,entry.saved e done,done.reply.delivered.report⟩

end Quic.PacketBuild.RISCV64
