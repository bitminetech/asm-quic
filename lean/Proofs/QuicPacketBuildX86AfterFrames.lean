import Proofs.QuicPacketBuildX86FramesPair
import Proofs.QuicPacketBuildX86CommitSites
import Proofs.QuicPacketBuildReported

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

open Quic.AppFrames.Registered (Views)
variable {xs : List UInt8} {gap : Nat} {d : FrameMap os.profile} {t : Cpu} {es : FramesLog}

structure AfterFrames (a : Invocation os) (t : Cpu) : Prop where
  active : Active a t 511 a.b.cursor
  reply : Reported os.profile a.b (bytes a.initial.mem) (bytes t.mem) (kept a)

structure AtReturn (a : Invocation os) (t : Cpu) : Prop where
  active : Active a t 534 a.b.cursor
  sent : Published os.profile a.b (bytes a.initial.mem) (bytes t.mem) (kept a)

theorem Positioned.blocked (e : Loaded l a) (h : Positioned a s 534)
    (init : a.b.space = 0) (bad : retryBudget a.b < retryCount a.b) : AtReturn a s :=
  ⟨h.active,h.placed.finishBlocked e.geometry init bad e.fields
    (fun _ fit => Quic.TPWrite.X86_64.read_word _ _ fit) (fun _ mem => List.mem_cons_of_mem _ mem)⟩

theorem framesInvoke (e : Loaded l a) (z : FramesImage a d) (h : BeforeFrames a s xs gap)
    (sel : Selected a.b (bytes a.initial.mem) xs gap) :
    ∃ es t, Route engine os.profile a.b (framesChildren a d)
      ([callEvent os.profile a.b .frames].map Observation.step ++ [.nested .frames es]) s t ∧
      FramesObserved a d es ∧ AfterFrames a t := by
  obtain ⟨path,v,entry⟩ := enterFrames e z h sel
  obtain ⟨events,t,run,seen,done⟩ := entry.run e z
  have back := framesBack h.active e entry done
  have data := done.reply.data e.geometry entry.head sel e.fields (fun _ fit => Quic.TPWrite.X86_64.read_word _ _ fit)
  exact ⟨events,t,.append (.block path (callScope e .frames)) run,seen,back,
    data,done.reply.fixed e.geometry entry.head,entry.saved e done,done.reply.delivered.report⟩

end Quic.PacketBuild.X86_64
