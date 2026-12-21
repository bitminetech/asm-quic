import Proofs.QuicPacketBuildToken
import Proofs.QuicPacketBuildARM64TokenSites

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

def tokenTestLog (b : Buffers) : List Event :=
  [⟨b.entry+332,4,[]⟩,
   ⟨b.entry+336,4,[]⟩]

theorem tokenTestScope (e : Loaded l a) : Scoped os.profile a.b (tokenTestLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 332)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 336)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

structure LengthReady (a : Invocation os) (t : Arm64.State) (xs : List UInt8) : Prop where
  active : Active a t 376 a.b.cursor
  sprec : reg t 26 = a.b.sprec
  placed : Prefix os.profile a.b (bytes a.initial.mem) (bytes t.mem)
    (kept a) xs
  dst : reg t 24 = a.b.atByte xs.length

structure NeedToken (a : Invocation os) (t : Arm64.State) : Prop where
  active : Active a t 340 a.b.cursor
  placed : Prefix os.profile a.b (bytes a.initial.mem) (bytes t.mem) (tokenSlots a)
    (sizedBytes a.b (bytes a.initial.mem))
  dst : reg t 0 = (a.b.atByte (sizedPos a.b))
  sprec : reg t 26 = a.b.sprec
  token : reg t 25 = BitVec.ofNat 64 (retryCount a.b)

theorem tokenTest (e : Loaded l a) (c : Sized a s) :
    ∃ t, Path engine os.profile a.b (tokenTestLog a.b) s t ∧
      (if retryCount a.b = 0 then LengthReady a t (initialBytes a.b (bytes a.initial.mem))
       else NeedToken a t) := by
  have h := c.active
  have g := e.geometry
  let u := inst332 s
  have r0 := at_inst332 e h.frame h.live h.pc
  have p : u.pc = a.b.entry+336 := by change s.pc+4 = _;rw [h.pc,BitVec.add_assoc];rfl
  have r1 := at_inst336 (s := u) e h.frame h.live p
  have cnt : reg u 25 = BitVec.ofNat 64 (retryCount a.b) := c.token
  rw [inst336,cnt,p] at r1
  by_cases z : retryCount a.b = 0
  · erw [if_pos (e.fields.retryZero.mpr z),show a.b.entry+336+40 = a.b.entry+376 by rw [BitVec.add_assoc];rfl] at r1
    simp only [if_pos z,initialEmpty z]
    refine ⟨_,r0.append r1,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.output,h.space,h.live,h.vectors,h.platform⟩,c.sprec,c.placed,?_⟩
    rw [sizedBytes_size];exact c.dst
  · erw [if_neg (mt e.fields.retryZero.mp z),show a.b.entry+336+4 = a.b.entry+340 by rw [BitVec.add_assoc];rfl] at r1
    simp only [if_neg z]
    exact ⟨_,r0.append r1,⟨h.frame,rfl,h.sp,h.arena,h.packet,h.connection,h.cursor,h.output,h.space,h.live,h.vectors,h.platform⟩,c.placed,c.dst,c.sprec,c.token⟩

end Quic.PacketBuild.ARM64
