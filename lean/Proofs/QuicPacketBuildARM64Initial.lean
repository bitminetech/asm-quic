import Proofs.QuicPacketBuildARM64RetrySites
import Proofs.QuicPacketBuildRetry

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

structure Positioned (a : Invocation os) (s : Arm64.State) (pc : Nat) : Prop where
  active : Active a s pc a.b.cursor
  sprec : reg s 26 = a.b.sprec
  placed : Prefix os.profile a.b (bytes a.initial.mem) (bytes s.mem) (kept a)
    (longBytes a.b (bytes a.initial.mem))
  dst : reg s 24 = (longCursor a.b)

def initialLog (b : Buffers) : List Event :=
  [⟨b.entry+216,4,[]⟩]

theorem initialScope (e : Loaded l a) : Scoped os.profile a.b (initialLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 216)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem initialBranch (e : Loaded l a) (c : LongHead a s) :
    ∃ t, Path engine os.profile a.b (initialLog a.b) s t ∧
      Positioned a t (if a.b.space = 0 then 220 else 376) := by
  have h := c.active
  have g := e.geometry
  have path := at_inst216 e h.frame h.live h.pc
  rw [inst216,h.space] at path
  by_cases init : a.b.space = 0
  · rw [if_pos (g.spaceZero.mpr init)] at path
    rw [if_pos init]
    refine ⟨_,path,⟨h.frame,?_,h.sp,h.arena,h.packet,h.connection,h.cursor,h.output,h.space,h.live,h.vectors,h.platform⟩,c.sprec,c.placed,c.dst⟩
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  · rw [if_neg (mt g.spaceZero.mp init)] at path
    rw [if_neg init]
    refine ⟨_,path,⟨h.frame,?_,h.sp,h.arena,h.packet,h.connection,h.cursor,h.output,h.space,h.live,h.vectors,h.platform⟩,c.sprec,c.placed,c.dst⟩
    change s.pc+160 = _
    rw [h.pc,BitVec.add_assoc];rfl

end Quic.PacketBuild.ARM64
