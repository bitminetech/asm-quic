import Expected.QuicStreamTellX86ReleaseCall
import Proofs.QuicStreamTellReleaseData
import Proofs.QuicStreamTellX86ReleaseInput
import Proofs.QuicStreamTellX86Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

namespace Quic.StreamTell.X86_64
open X86
open Quic.Baseline Quic.StreamTell.Registered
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

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : Cpu} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load os.profile} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children Cpu}
    {rs : RoomLog} {ys : StreamLog} {block : Block}

open Quic.StreamFree (Shape shape advance)

variable {tx : List Nat} {top : Shape}

variable {f : Late}

open Quic.TPRead.Registered (readsImage)
open Quic.StreamFree.Registered (Resources)
open Quic.StreamAdvance.X86_64 (MemoryFrame bytes_address)

variable {deps : Dependencies os.profile}

theorem AtRelease.granted (k : AtRelease a m slots s) (e : Loaded l a)
    (z : ReleaseImage a deps) (input : Resources (bytes s.mem) (releaseBuffers a deps s)) :
    Quic.StreamFree.X86_64.Loaded (releaseLoad os (a.calls (releaseSite os.profile))) (destructor a deps s input) := by
  have g := e.geometry
  have frame := k.launched.frame
  have base := releaseTarget e.located
  have eq := k.args e deps
  have pc : s.rip = (a.calls (releaseSite os.profile)).actualEntry := k.launched.pc.trans base.symm
  have link : s.mem.readSize .q s.regs.rsp = continuation (a.calls (releaseSite os.profile)) :=
    k.launched.link.trans (resume_eq e .release)
  have full : readsImage s.mem.read a.b.entry (fetchImage os.profile) :=
    by have text := (frame.text e).wrapper;cases os <;> exact text
  have incoming : StreamFree.Registered.callerBinding (a.calls (releaseSite os.profile)) (releaseBuffers a deps s)
      s.mem.read (fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i)) := by
    rw [eq]
    apply e.located.releaseLinked e.link e.incoming.1 g full
    exact fun v n hit i hi => (e.executable _ (offset_in g.code hit hi)).1
  have geo : StreamFree.Registered.Geometry os.profile (releaseBuffers a deps s) := by
    rw [eq];exact z.span.geometry g e.incoming.1 e.located e.link
  have image := z.image s.mem (fun r hr v hit => frame _
    (z.span.protectedData r hr v hit).notWritable)
  rw [← base] at image
  obtain ⟨wrapper,heap,conn,index,slot⟩ := image
  have stack : s.regs.rsp.toNat % 16 = 8 := by
    rw [k.launched.sp];exact g.nested_aligned.trans (by cases os <;> rfl)
  let b := releaseBuffers a deps s
  have exe : ∀ r ∈ b.images os.profile, ∀ v, r.Contains v → a.executable v ∧ canonical v = true := by
    unfold b;rw [eq];exact z.executable
  have canonicalRet := (e.executable _ (releaseResume g e.incoming.1 e.located e.link)).2
  have rd : ∀ v, b.stateRegion.Contains v ∨ b.offsetRegion.Contains v ∨
      (b.stackRead os.profile).Contains v → a.readable v ∧ canonical v = true := by
    unfold b;rw [eq]
    intro v hit
    apply e.readable
    rcases hit with state|arg|stack
    · exact .inl state
    · exact .inr (.inr (.inr (submem (Geometry.scratchStack _ _) (submem g.offsetCell arg))))
    · exact .inr (.inr (.inr (submem (Geometry.scratchStack _ _)
        (submem (releaseStack os.profile a.b a.calls deps) stack))))
  have wr : ∀ v, b.stateRegion.Contains v ∨ (b.stackWrite os.profile).Contains v →
      a.writable v ∧ canonical v = true := by
    unfold b;rw [eq]
    intro v hit
    exact e.writable v (hit.imp_right (fun h => .inr (.inr (submem (releaseWrite _ _ _ _) h))))
  cases os <;> exact ⟨rfl,pc,k.launched.live,z.span.linked,incoming,link,wrapper,heap,conn,index,slot,
    geo,stack,k.launched.direction,exe,canonicalRet,rd,wr⟩

end Quic.StreamTell.X86_64
