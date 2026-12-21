import Expected.QuicStreamTellARM64ReleaseCall
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamTellARM64ReleaseInput
import Proofs.QuicStreamTellARM64Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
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

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Arm64.State} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load os.profile} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children Arm64.State}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (Resources)
open Quic.StreamAdvance.ARM64 (MemoryFrame bytes_address)

variable {deps : Dependencies os.profile}

theorem AtRelease.granted (k : AtRelease a m slots s) (e : Loaded l a)
    (z : ReleaseImage a deps) (input : Resources (bytes s.mem) (releaseBuffers a deps s)) :
    Quic.StreamFree.ARM64.Loaded (releaseLoad os (a.calls (releaseSite os.profile))) (destructor a deps s input) := by
  have g := e.geometry
  have frame := k.launched.frame
  have base := releaseTarget e.located
  have eq := k.args e deps
  have pc : s.pc = (a.calls (releaseSite os.profile)).actualEntry := k.launched.pc.trans base.symm
  have link : reg s 30 = continuation (a.calls (releaseSite os.profile)) :=
    k.launched.link.trans (resume_eq e .release)
  have full : readsImage s.mem.read8 a.b.entry (fetchImage os.profile) :=
    (frame.text e).linked
  have incoming : StreamFree.Registered.callerBinding (a.calls (releaseSite os.profile)) (releaseBuffers a deps s)
      s.mem.read8 (fun v n => s.mem.canExec v n = true) := by
    rw [eq]
    apply e.located.releaseLinked e.link e.incoming.1 g full
    exact fun v n hit => (MemoryFrame.executable frame _ _).trans (e.executable _ _ hit)
  have geo : StreamFree.Registered.Geometry os.profile (releaseBuffers a deps s) := by
    rw [eq];exact z.span.geometry g e.incoming.1 e.located e.link
  have image := z.image s.mem (fun r hr v hit => MemoryFrame.outside frame _
    (z.span.protectedData r hr v hit).notWritable) (MemoryFrame.perm frame)
  rw [← eq,← base] at image
  obtain ⟨wrapper,heap,conn,index,slot,exe⟩ := image
  have stack : s.sp.toNat % 16 = 0 := by
    rw [k.launched.sp];exact g.nested_aligned.trans (by cases os <;> rfl)
  let b := releaseBuffers a deps s
  have rd : ∀ v n, inside b.stateRegion v n ∨ inside b.offsetRegion v n ∨
      inside (b.stackRead os.profile) v n → s.mem.canRead v n = true := by
    unfold b;rw [eq]
    intro v n hit
    apply frame.read e
    rcases hit with state|arg|stack
    · exact .inl state
    · exact .inr (.inr (.inr (subinside (Geometry.scratchStack _ _) (subinside g.offsetCell arg))))
    · exact .inr (.inr (.inr (subinside (Geometry.scratchStack _ _)
        (subinside (releaseStack os.profile a.b a.calls deps) stack))))
  have wr : ∀ v n, inside b.stateRegion v n ∨ inside (b.stackWrite os.profile) v n →
      s.mem.canWrite v n = true := by
    unfold b;rw [eq]
    intro v n hit
    exact frame.write e v n (hit.imp_right (fun h => .inr (.inr (subinside (releaseWrite _ _ _ _) h))))
  cases os <;> exact ⟨rfl,pc,k.launched.live,z.span.linked,incoming,link,wrapper,heap,conn,index,slot,
    exe,geo,stack,rd,wr⟩

end Quic.StreamTell.ARM64
