import Proofs.QuicStreamTellBypass
import Proofs.QuicStreamTellARM64FinOffsets
import Proofs.QuicStreamTellARM64ResetFlag
import Proofs.QuicStreamTellARM64AckCount
import Proofs.QuicStreamTellARM64FinTold
import Proofs.QuicStreamTellARM64FinFlags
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

def beforeLate : Late → Nat
  | .fin => finalPC
  | .reset => afterLate .fin
  | .ack => afterLate .reset

def noticeGuardLog (b : Buffers) (w : Address) : Late → List Event
  | .fin => if w &&& 256 = 0 then
      (finFlagsLog b ++ finToldLog b) ++ (if w &&& 24576 = 0 then finOffsetsLog b else [])
    else finFlagsLog b
  | .reset => resetFlagLog b
  | .ack => ackCountLog b

theorem noticeGuardLength (b : Buffers) (w : Address) (f : Late) : (noticeGuardLog b w f).length ≤ 10 := by
  cases f <;> simp only [noticeGuardLog] <;> repeat' first | split | simp [finFlagsLog,finToldLog,finOffsetsLog,resetFlagLog,ackCountLog]

theorem checkLate (e : Loaded l a) (f : Late)
    (act : Active a s (beforeLate f)) (bank : Installed os.profile a.b m (bytes s.mem) (staged a))
    (view : Snapshot a.b m q state) :
    ∃ t, Path engine os.profile a.b (noticeGuardLog a.b (flags state) f) s t ∧
      Scoped os.profile a.b (noticeGuardLog a.b (flags state) f) ∧
      Active a t (if f.bypass q state then afterLate f else roomStart f.site) ∧
      Installed os.profile a.b m (bytes t.mem) (staged a) := by
  have g := e.geometry
  have flag : wordAt (bytes s.mem) (a.b.stream+48) = flags state :=
    (bank.streamField g (d := 48) (by decide)).trans view.flag
  cases f with
  | reset =>
    obtain ⟨t,path,same,next⟩ := resetFlag e act flag
    simp only [Late.bypass,decide_eq_true_eq]
    exact ⟨t,path,resetFlagScope e,next,by rw [same];exact bank⟩
  | ack =>
    obtain ⟨t,path,same,next⟩ := ackCount e act
      ((bank.streamField g (d := 112) (by decide)).trans view.acked)
      ((bank.streamField g (d := 344) (by decide)).trans view.ackTold)
    simp only [Late.bypass,decide_eq_true_eq]
    exact ⟨t,path,ackCountScope e,next,by rw [same];exact bank⟩
  | fin =>
    obtain ⟨u,first,eq1,one,keep⟩ := finFlags e act flag
    simp only [Late.bypass,decide_eq_true_eq,noticeGuardLog]
    by_cases h : flags state &&& 256 = 0
    case neg =>
      rw [if_neg h] at one
      have bad : flags state &&& 24832 ≠ 0 := fun z => h ((finMask _).mp z).1
      rw [if_neg h,if_pos (Or.inl bad)]
      exact ⟨u,first,finFlagsScope e,one,by rw [eq1];exact bank⟩
    rw [if_pos h] at one
    rw [if_pos h]
    obtain ⟨v,second,eq2,two,_⟩ := finTold e one keep
    have prefixPath := first.append second
    have scope := (finFlagsScope e).append (finToldScope e)
    by_cases j : flags state &&& 24576 = 0
    case neg =>
      have bad : flags state &&& 24832 ≠ 0 := fun z => j ((finMask _).mp z).2
      rw [if_neg j] at two
      rw [if_neg j,List.append_nil,if_pos (Or.inl bad)]
      exact ⟨v,prefixPath,scope,two,by rw [eq2,eq1];exact bank⟩
    rw [if_pos j] at two
    rw [if_pos j]
    have good := (finMask _).mpr ⟨h,j⟩
    have atNext : Installed os.profile a.b m (bytes v.mem) (staged a) := by rw [eq2,eq1];exact bank
    obtain ⟨t,last,same,next⟩ := finOffsets e two
      ((atNext.streamField g (d := 328) (by decide)).trans view.finalSize)
      ((atNext.streamField g (d := 312) (by decide)).trans view.cursor)
    refine ⟨t,prefixPath.append last,scope.append (finOffsetsScope e),?_,by rw [same];exact atNext⟩
    by_cases eq : state.credit.streamFinal = state.credit.stream.consumed
    · rw [if_pos eq] at next
      rw [if_neg (not_or.mpr ⟨fun h => h good,fun h => h eq⟩)]
      exact next
    · rw [if_neg eq] at next
      rw [if_pos (Or.inr eq)]
      exact next

end Quic.StreamTell.ARM64
