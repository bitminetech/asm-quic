import Proofs.QuicPacketBuildX86Fixed

namespace Quic.PacketBuild.X86_64
open X86
open Quic.Baseline Quic.PacketBuild.Registered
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

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.X86_64 (read_word)
variable {n : Nat}

open Quic.StreamFrame.Registered (ByteWrite)

structure Destination (a : Invocation os) (s : Cpu) : Prop where
  active : Active a s 175 a.b.cursor
  placed : Prefix os.profile a.b (bytes a.initial.mem) (bytes s.mem) (kept a) (longDest a.b (bytes a.initial.mem))
  dst : s.regs.rdi = (a.b.atByte (6+a.b.destinationSize))

def destLog (b : Buffers) :=
  tagLog b ++ (fixedLog b ++ copyLog .long b (destMove b 6))

theorem destScope (e : Loaded l a) : Scoped os.profile a.b (destLog a.b) :=
  (tagScope e).append ((fixedScope e).append (copyScope (j := .long) e (e.geometry.destRoom (n := 6) (by decide))))

theorem destCost {b : Buffers} (g : Geometry os.profile b) : (destLog b).length ≤ 154 := by
  simp only [destLog,List.length_append]
  have h := copyCost .long b (destMove b 6)
  change _ ≤ 7*b.destinationSize+1 at h
  have : (fixedLog b).length = 7 := rfl
  have := tagCost b
  have := g.cid
  omega

theorem destPath (e : Loaded l a) (c : HeaderStart a s 130) (long : a.b.space ≠ 2) :
    ∃ t, Path engine os.profile a.b (destLog a.b) s t ∧ Destination a t := by
  obtain ⟨z,r,c1,tag⟩ := chooseTag e c long
  obtain ⟨u,setup,ready⟩ := fixedSetup e c1 tag
  obtain ⟨v,copy,h,put,dst⟩ := copyRun e ready (e.geometry.destRoom (by decide)) rfl
  exact ⟨v,r.append (setup.append copy),h,put,dst⟩

end Quic.PacketBuild.X86_64
