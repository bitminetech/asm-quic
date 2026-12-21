import Proofs.QuicStreamTellBypass
import Proofs.QuicStreamTellRISCV64FinOffsets
import Proofs.QuicStreamTellRISCV64ResetFlag
import Proofs.QuicStreamTellRISCV64AckCount
import Proofs.QuicStreamTellRISCV64FinFlags
import Proofs.QuicStreamTellRISCV64Partial
import Proofs.QuicStreamTellNotify
import Proofs.QuicStreamTellRetained

noncomputable section
namespace Quic.StreamTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamTell.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 16000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {j : NoticeSite} {slots : List (Nat × Address)}

variable {q : Request} {state : Quic.StreamTell.State} {t : RAMMachine} {es : RoomLog}

open Quic.StreamFree.Registered (wordAt)

variable {x : Segment} {xs : List Segment}

variable {inner : Load .linuxRV} {n count : Nat}

open Quic.HeapAlloc (Heap Block)
open Quic.HeapFree (allocatedBlock)

variable {initial : Bytes} {start : Nat} {rest : Children RAMMachine}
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
    (act : Active l a s (beforeLate f)) (bank : Installed .linuxRV a.b m (bytes a s) (staged a))
    (view : Snapshot a.b m q state) :
    ∃ t, Path engine .linuxRV a.b (noticeGuardLog a.b (flags state) f) s t ∧
      Scoped .linuxRV a.b (noticeGuardLog a.b (flags state) f) ∧
      Active l a t (if f.bypass q state then afterLate f else roomStart f.site) ∧
      Installed .linuxRV a.b m (bytes a t) (staged a) := by
  have g := e.geometry
  have flag : wordAt (bytes a s) (a.b.stream+48) = flags state :=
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
    have atNext : Installed .linuxRV a.b m (bytes a u) (staged a) := by rw [eq1];exact bank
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

end Quic.StreamTell.RISCV64
