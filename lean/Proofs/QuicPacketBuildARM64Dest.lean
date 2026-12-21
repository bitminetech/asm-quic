import Proofs.QuicPacketBuildARM64Fixed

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

open Quic.StreamFrame.Registered (ByteWrite)

structure Destination (a : Invocation os) (s : Arm64.State) : Prop where
  active : Active a s 196 a.b.cursor
  sprec : reg s 26 = a.b.sprec
  placed : Prefix os.profile a.b (bytes a.initial.mem) (bytes s.mem) (kept a) (longDest a.b (bytes a.initial.mem))
  dst : reg s 0 = (a.b.atByte (6+a.b.destinationSize))

def destLog (b : Buffers) :=
  fixedLog b ++ copyLog .long b (destMove b 6)

theorem destScope (e : Loaded l a) : Scoped os.profile a.b (destLog a.b) :=
  (fixedScope e).append (copyScope (j := .long) e (e.geometry.destRoom (n := 6) (by decide)))

theorem destCost {b : Buffers} (g : Geometry os.profile b) : (destLog b).length ≤ 154 := by
  simp only [destLog,List.length_append]
  have h := copyCost .long b (destMove b 6)
  change _ ≤ 7*b.destinationSize+1 at h
  have : (fixedLog b).length = 9 := rfl
  have := g.cid
  omega

theorem destPath (e : Loaded l a) (c : HeaderStart a s 140) (long : a.b.space ≠ 2) :
    ∃ t, Path engine os.profile a.b (destLog a.b) s t ∧ Destination a t := by
  obtain ⟨u,setup,ready⟩ := fixedSetup e c long
  obtain ⟨v,copy,h,sprec,put,dst⟩ := copyRun e ready (e.geometry.destRoom (by decide)) rfl
  exact ⟨v,setup.append copy,h,sprec,put,dst⟩

end Quic.PacketBuild.ARM64
