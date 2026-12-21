import Proofs.QuicStreamTellRISCV64Schedule
import Proofs.QuicStreamTellRISCV64Partial
import Proofs.QuicStreamTellRemaining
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

variable {other : Invocation}

theorem schedulePair {log log' : ReceiveLog rest.Log} {out out' : Quic.StreamTell.State}
    {post post' : Shape} {more more' : Bool}
    (same : a.b = other.b) (links : a.calls = other.calls)
    (one : schedule a inner rest q xs state top log out post more)
    (two : schedule other inner rest q xs state top log' out' post' more') :
    log = log' ∧ out = out' ∧ post = post' ∧ more = more' := by
  induction xs generalizing state top log log' with
  | nil =>
    rw [schedule] at one two
    obtain ⟨rfl,rfl,rfl,rfl⟩ := one
    obtain ⟨rfl,rfl,rfl,rfl⟩ := two
    rw [same]
    exact ⟨rfl,rfl,rfl,rfl⟩
  | cons x xs ih =>
    rw [schedule] at one two
    by_cases gap : x.offset ≠ state.credit.stream.consumed.toNat
    · rw [if_pos gap] at one two
      obtain ⟨rfl,rfl,rfl,rfl⟩ := one
      obtain ⟨rfl,rfl,rfl,rfl⟩ := two
      rw [same]
      exact ⟨rfl,rfl,rfl,rfl⟩
    rw [if_neg gap] at one two
    by_cases small : room q state < 40
    · rw [if_pos small] at one two
      obtain ⟨⟨rs,h,rfl⟩,rfl,rfl,rfl⟩ := one
      obtain ⟨⟨rs',h',rfl⟩,rfl,rfl,rfl⟩ := two
      obtain rfl := h.same h' same links
      exact ⟨shortLogSame same rfl rs,rfl,rfl,rfl⟩
    rw [if_neg small] at one two
    by_cases lt : selectedSize q state x < x.data.length
    · rw [if_pos lt] at one two
      obtain ⟨⟨rs,ys,h,u,rfl⟩,rfl,rfl,rfl⟩ := one
      obtain ⟨⟨rs',ys',h',u',rfl⟩,rfl,rfl,rfl⟩ := two
      obtain rfl := h.same h' same links
      obtain rfl := u.same u' same links
      exact ⟨partialLogSame same links rfl rfl _ _ rs ys,rfl,rfl,rfl⟩
    rw [if_neg lt] at one two
    obtain ⟨rs,ys,zs,tail,h,rfl,left⟩ := one
    obtain ⟨rs',ys',zs',tail',h',rfl,right⟩ := two
    rw [same] at left
    obtain ⟨eq,eq',shape,stop⟩ := ih left right
    have front := FullSeen.pair (x := x) (y := x) (rest := rest) h h' same links rfl rfl (room q state)
    exact ⟨by rw [front,eq];rfl,eq',shape,stop⟩

end Quic.StreamTell.RISCV64
