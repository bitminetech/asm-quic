import Proofs.QuicPacketBuildHeaderBytes
import Proofs.QuicPacketBuildRISCV64InlineWalk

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

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

variable {j : MoveSite} {q : Transfer} {xs : List UInt8} {slots : List (Nat × Address)}

def copyLog (j : MoveSite) (b : Buffers) (q : Transfer) : List Event :=
  gateLog j b ++ byteLog j b q 0 q.count

theorem copyScope (e : Loaded l a) (r : Room a.b q) : Scoped .linuxRV a.b (copyLog j a.b q) :=
  (gateScope j e).append (byteLogScope j e r (Nat.zero_add _))

theorem copyCost (j : MoveSite) (b : Buffers) (q : Transfer) :
    (copyLog j b q).length ≤ 7*q.count+1 := by
  rw [copyLog,List.length_append]
  have h := byteLogCost j b q 0 q.count
  have : (gateLog j b).length = 1 := rfl
  omega

structure ReadyMove (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (j : MoveSite)
    (q : Transfer) (slots : List (Nat × Address)) (xs : List UInt8) : Prop where
  active : Active l a s j.off a.b.cursor
  sprec : HasWord s 24 a.b.sprec
  placed : Prefix .linuxRV a.b (bytes a a.initial) (bytes a s) slots xs
  dst : HasWord s 10 (q.dst a.b)
  src : HasWord s 11 (q.src)
  count : HasWord s 12 (BitVec.ofNat 64 q.count)

theorem copyRun (e : Loaded l a) (m : ReadyMove l a s j q slots xs)
    (room : Room a.b q) (pos : q.pos = xs.length) :
    ∃ t, Path engine .linuxRV a.b (copyLog j a.b q) s t ∧
      Active l a t (j.off+18) a.b.cursor ∧
      HasWord t 24 a.b.sprec ∧
      Prefix .linuxRV a.b (bytes a a.initial) (bytes a t) slots (xs ++ q.data (bytes a a.initial)) ∧
      HasWord t 10 (q.endAt a.b) := by
  have h : Inline l a q (bytes a s) s j.off 0 q.count :=
    ⟨m.active,m.sprec,Progress.start room _,Nat.zero_add _,
      by simpa [address] using m.dst,
      by simpa [address] using m.src,m.count⟩
  obtain ⟨t,path,act,sprec,put,dst⟩ := inlineWalk j e h
  exact ⟨t,path,act,sprec,m.placed.copy e.geometry room put pos,dst⟩

end Quic.PacketBuild.RISCV64
