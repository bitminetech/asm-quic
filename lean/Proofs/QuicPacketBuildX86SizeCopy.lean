import Proofs.QuicPacketBuildSized
import Proofs.QuicPacketBuildX86Feed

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

def sizeLog (p : Profile) (b : Buffers) :=
  feedRetryLog p b ++ fieldCopyLog p b (15+b.destinationSize) .retry 0 (VarField.retry.encoded b).length

theorem sizeScope (e : Loaded l a) : Scoped os.profile a.b (sizeLog os.profile a.b) :=
  (feedRetryScope e).append (fieldCopyScope e e.geometry.sizedFit (Nat.zero_add _))

theorem sizeCost (p : Profile) (b : Buffers) : (sizeLog p b).length ≤ 66 := by
  rw [sizeLog,List.length_append,fieldCopyCost]
  have : (feedRetryLog p b).length = 6 := rfl
  have := VarField.retry.small b
  omega

structure Sized (a : Invocation os) (t : Cpu) : Prop where
  active : Active a t 316 a.b.cursor
  placed : Prefix os.profile a.b (bytes a.initial.mem) (bytes t.mem) (tokenSlots a)
    (sizedBytes a.b (bytes a.initial.mem))
  dst : t.regs.rdi = (a.b.atByte (sizedPos a.b))

theorem sizePath (e : Loaded l a) (c : SizeReady a s) :
    ∃ t, Path engine os.profile a.b (sizeLog os.profile a.b) s t ∧ Sized a t := by
  obtain ⟨v,_,bank⟩ := c.placed.written
  have h : PutResult a v a.b.cursor
      (putSaved os.profile (a.b.atByte (15+a.b.destinationSize)) (tokenSlots a)) .retry s :=
    ⟨c.active,bank,c.current,c.zero⟩
  obtain ⟨u,r0,moving⟩ := feedRetry e h e.geometry.sizedFit
  obtain ⟨t,r1,act,put,dst⟩ := copyField e moving
  have pos := c.placed.add e.geometry put (longBytes_size _ _).symm e.geometry.sizedFit
  obtain ⟨w,hw,bank'⟩ := pos.written
  exact ⟨t,r0.append r1,act,⟨pos.fit,w,hw,bank'.drop.drop⟩,dst⟩

end Quic.PacketBuild.X86_64
