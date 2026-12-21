import Proofs.QuicStreamTellBypass
import Proofs.QuicStreamTellX86FinOffsets
import Proofs.QuicStreamTellX86ResetFlag
import Proofs.QuicStreamTellX86AckCount
import Proofs.QuicStreamTellX86FinFlags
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

def beforeLate : Late → Nat
  | .fin => finalPC
  | .reset => afterLate .fin
  | .ack => afterLate .reset

def noticeGuardLog (b : Buffers) (w : Address) : Late → List Event
  | .fin => if w &&& 24832 = 0 then finFlagsLog b ++ finOffsetsLog b else finFlagsLog b
  | .reset => resetFlagLog b
  | .ack => ackCountLog b

theorem noticeGuardLength (b : Buffers) (w : Address) (f : Late) : (noticeGuardLog b w f).length ≤ 10 := by
  cases f <;> simp only [noticeGuardLog] <;> repeat' first | split | simp [finFlagsLog,finOffsetsLog,resetFlagLog,ackCountLog]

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
    obtain ⟨u,first,eq1,one⟩ := finFlags e act flag
    simp only [Late.bypass,decide_eq_true_eq,noticeGuardLog]
    by_cases h : flags state &&& 24832 = 0
    case neg =>
      rw [if_neg h] at one
      have bad : flags state &&& 24832 ≠ 0 := h
      rw [if_neg h,if_pos (Or.inl bad)]
      exact ⟨u,first,finFlagsScope e,one,by rw [eq1];exact bank⟩
    rw [if_pos h] at one
    rw [if_pos h]
    have good := h
    have atNext : Installed os.profile a.b m (bytes u.mem) (staged a) := by rw [eq1];exact bank
    obtain ⟨t,last,same,next⟩ := finOffsets e one
      ((atNext.streamField g (d := 328) (by decide)).trans view.finalSize)
      ((atNext.streamField g (d := 312) (by decide)).trans view.cursor)
    refine ⟨t,first.append last,(finFlagsScope e).append (finOffsetsScope e),?_,by rw [same];exact atNext⟩
    by_cases eq : state.credit.streamFinal = state.credit.stream.consumed
    · rw [if_pos eq] at next
      rw [if_neg (not_or.mpr ⟨fun h => h good,fun h => h eq⟩)]
      exact next
    · rw [if_neg eq] at next
      rw [if_pos (Or.inr eq)]
      exact next

end Quic.StreamTell.X86_64
