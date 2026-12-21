import Proofs.QuicPacketBuildSized
import Proofs.QuicPacketBuildARM64Feed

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

def sizeLog (p : Profile) (b : Buffers) :=
  feedRetryLog p b ++ fieldCopyLog p b (15+b.destinationSize) .retry 0 (VarField.retry.encoded b).length

theorem sizeScope (e : Loaded l a) : Scoped os.profile a.b (sizeLog os.profile a.b) :=
  (feedRetryScope e).append (fieldCopyScope e e.geometry.sizedFit (Nat.zero_add _))

theorem sizeCost (p : Profile) (b : Buffers) : (sizeLog p b).length ≤ 66 := by
  rw [sizeLog,List.length_append,fieldCopyCost]
  have : (feedRetryLog p b).length = 5 := rfl
  have := VarField.retry.small b
  omega

structure Sized (a : Invocation os) (t : Arm64.State) : Prop where
  active : Active a t 332 a.b.cursor
  placed : Prefix os.profile a.b (bytes a.initial.mem) (bytes t.mem) (tokenSlots a)
    (sizedBytes a.b (bytes a.initial.mem))
  dst : reg t 0 = (a.b.atByte (sizedPos a.b))
  sprec : reg t 26 = a.b.sprec
  token : reg t 25 = BitVec.ofNat 64 (retryCount a.b)

theorem sizePath (e : Loaded l a) (c : SizeReady a s) :
    ∃ t, Path engine os.profile a.b (sizeLog os.profile a.b) s t ∧ Sized a t := by
  obtain ⟨v,_,bank⟩ := c.placed.written
  have h : PutResult a v a.b.cursor
      (putSaved os.profile (a.b.atByte (15+a.b.destinationSize)) (tokenSlots a)) .retry s :=
    ⟨c.active,bank,c.current,c.zero,c.sprec,c.token⟩
  obtain ⟨u,r0,moving⟩ := feedRetry e h e.geometry.sizedFit
  obtain ⟨t,r1,act,sprec,token,put,dst⟩ := copyField e moving
  have pos := c.placed.add e.geometry put (longBytes_size _ _).symm e.geometry.sizedFit
  obtain ⟨w,hw,bank'⟩ := pos.written
  exact ⟨t,r0.append r1,act,⟨pos.fit,w,hw,bank'.drop.drop⟩,dst,sprec,token⟩

end Quic.PacketBuild.ARM64
