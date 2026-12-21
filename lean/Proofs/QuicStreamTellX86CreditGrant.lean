import Proofs.QuicStreamTellX86CreditKey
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

open Quic.StreamAdvance.X86_64 (MemoryFrame bytes_address)

theorem AtCredit.granted (k : AtCredit a m s) (e : Loaded l a) (z : CreditImage a)
    (view : Snapshot a.b m q state) (ok : Quic.StreamCredit.valid q.windows state.credit) :
    Quic.StreamCredit.X86_64.Loaded (creditOS os) (creditLoad os (a.calls (creditSite os.profile))) s := by
  have g := e.geometry
  have base := creditEntry e
  have key := k.key e view
  change Quic.StreamCredit.X86_64.publicKey (os := creditOS os) (creditLoad os (a.calls (creditSite os.profile))) s = _ at key
  have geo := z.span.geometry g e.located e.link e.incoming.1 ok
  have ret := creditReturn g e.located e.link e.incoming.1
  have top : os.profile.stack = 8 := by cases os <;> rfl
  rw [top] at ret
  have back : (a.b.code os.profile).Contains (continuation (a.calls (creditSite os.profile))) :=
    ⟨ret.1,by have := ret.2;change _ + 1 ≤ _ at this;omega⟩
  have jump := k.launched.link
  rw [resume_eq e] at jump
  have frame := k.launched.frame
  have identity : (creditLoad os (a.calls (creditSite os.profile))).linkedEntry = Quic.StreamCredit.linkedEntry (creditOS os).profile ∧
      (creditLoad os (a.calls (creditSite os.profile))).linkedCall ∈ Quic.StreamCredit.linkedCalls (creditOS os).profile := by
    have eq := creditLink e.link
    cases os <;> exact eq
  have prof : (creditOS os).profile = os.profile := by cases os <;> rfl
  refine ⟨identity,?_,k.launched.pc.trans base.symm,k.launched.live,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [key,prof];exact geo
  · rw [base]
    apply z.image _
    intro v hit
    have eq := frame.outside _ (z.span.protectedData _ hit)
    exact congrArg UInt8.toBitVec ((bytes_address s.mem _).symm.trans (eq.trans (bytes_address a.initial.mem _)))
  · rw [k.launched.sp];exact g.nested_aligned.trans top
  · rw [creditResume];exact jump
  · rw [k.args]
    intro v hv
    have hit := (g.creditRead hv).1
    exact (e.readable v (.inl ⟨hit.1,by have := hit.2;omega⟩)).2
  · rw [creditResume];exact (e.executable _ back).2
  · intro i hi
    rw [base]
    have fit : i < Quic.StreamCredit.imageExtent os.profile := by
      have bound : ∀ d ∈ Quic.StreamCredit.X86_64.offsets, d < 169 := by decide +kernel
      cases os <;> exact bound _ hi
    exact (z.executable _ (offset_in z.span.valid (a := a.b.child .credit)
      (w := Quic.StreamCredit.imageExtent os.profile) ⟨Nat.le_refl _,Nat.le_refl _⟩ fit)).2
  · rw [key,creditResume,prof]
    exact z.span.apart _ back

end Quic.StreamTell.X86_64
