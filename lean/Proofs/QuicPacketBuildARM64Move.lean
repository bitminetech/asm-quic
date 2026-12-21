import Proofs.QuicPacketBuildHeaderBytes
import Proofs.QuicPacketBuildARM64InlineWalk

namespace Quic.PacketBuild.ARM64
open Quic.Baseline Quic.PacketBuild.Registered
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

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

variable {j : MoveSite} {q : Transfer} {xs : List UInt8} {slots : List (Nat × Address)}

def copyLog (j : MoveSite) (b : Buffers) (q : Transfer) : List Event :=
  gateLog j b ++ byteLog j b q 0 q.count

theorem copyScope (e : Loaded l a) (r : Room a.b q) : Scoped os.profile a.b (copyLog j a.b q) :=
  (gateScope j e).append (byteLogScope j e r (Nat.zero_add _))

theorem copyCost (j : MoveSite) (b : Buffers) (q : Transfer) :
    (copyLog j b q).length ≤ 7*q.count+1 := by
  rw [copyLog,List.length_append]
  have h := byteLogCost j b q 0 q.count
  have : (gateLog j b).length = 1 := rfl
  omega

structure ReadyMove (a : Invocation os) (s : Arm64.State) (j : MoveSite)
    (q : Transfer) (slots : List (Nat × Address)) (xs : List UInt8) : Prop where
  active : Active a s j.off a.b.cursor
  sprec : reg s 26 = a.b.sprec
  placed : Prefix os.profile a.b (bytes a.initial.mem) (bytes s.mem) slots xs
  dst : reg s 0 = (q.dst a.b)
  src : reg s 1 = (q.src)
  count : reg s 2 = (BitVec.ofNat 64 q.count)

theorem copyRun (e : Loaded l a) (m : ReadyMove a s j q slots xs)
    (room : Room a.b q) (pos : q.pos = xs.length) :
    ∃ t, Path engine os.profile a.b (copyLog j a.b q) s t ∧
      Active a t (j.off+20) a.b.cursor ∧
      reg t 26 = a.b.sprec ∧
      Prefix os.profile a.b (bytes a.initial.mem) (bytes t.mem) slots (xs ++ q.data (bytes a.initial.mem)) ∧
      reg t 0 = (q.endAt a.b) := by
  have h : Inline a q (bytes s.mem) s j.off 0 q.count :=
    ⟨m.active,m.sprec,Progress.start room _,Nat.zero_add _,
      by simpa [Quic.StreamRead.address] using m.dst,
      by simpa [Quic.StreamRead.address] using m.src,m.count⟩
  obtain ⟨t,path,act,sprec,put,dst⟩ := inlineWalk j e h
  exact ⟨t,path,act,sprec,m.placed.copy e.geometry room put pos,dst⟩

end Quic.PacketBuild.ARM64
