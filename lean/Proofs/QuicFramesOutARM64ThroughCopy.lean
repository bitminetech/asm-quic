import Proofs.QuicFramesOutARM64CopyBack
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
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

variable {q : Quic.FramesOut.State}


def payloadEnd (b : Buffers) (q : Quic.FramesOut.State) := payloadStart b q + sendCount b q

def copySlots (a : Invocation os) (q : Quic.FramesOut.State) :=
  (216,a.b.atByte (payloadEnd a.b q))::(208,sendWord a.b q)::cryptoSlots a q

def payloadState (a : Invocation os) (q : Quic.FramesOut.State) :=
  extend (headerState a.b q) (payloadBytes a.b q (bytes a.initial.mem))

theorem payloadRoomOf (go : emitCrypto a.b q = true) :
    PayloadRoom a.b q (payloadStart a.b q) := by
  refine ⟨go,?_⟩
  unfold payloadStart
  rw [← Nat.add_assoc]
  exact pairRoom go

theorem payloadLength (go : emitCrypto a.b q = true) :
    (payloadState a q).app.wire.length = payloadEnd a.b q := by
  simp only [payloadState,extend,List.length_append,headerLength,(payloadRoomOf go).length,payloadEnd]

structure BeforeCopy (a : Invocation os) (s : Arm64.State) (q : Quic.FramesOut.State) : Prop where
  active : Active a s 844 (sizeCursor a.b q)
  dst : reg s 0 = (a.b.atByte (payloadStart a.b q))
  src : reg s 1 = (sourceAt a.b q)
  count : reg s 2 = (cell os.profile a.b (countSlot os.profile))
  state : ∃ m, Installed os.profile a.b m (bytes s.mem) (copySlots a q) ∧
    DataView os.profile a.b (bytes a.initial.mem) m (headerState a.b q)

structure AfterCopy (a : Invocation os) (t : Arm64.State) (q : Quic.FramesOut.State) : Prop where
  active : Active a t 848 (sizeCursor a.b q)
  state : ∃ m, Installed os.profile a.b m (bytes t.mem) (copySlots a q) ∧
    DataView os.profile a.b (bytes a.initial.mem) m (payloadState a q)

noncomputable def alignedTrace (α : Type) (a : Invocation os) (q : Quic.FramesOut.State) :
    List (Observation (Sum CopyLog α)) :=
  [.step (callEvent a.b .cryptoCopy)] ++
    [.nested .copy (.inl (copyEvents a q (payloadStart a.b q)))]

theorem throughCopyCall (e : Loaded l a) (z : CopyImage a) (rest : Children Arm64.State)
    (before : BeforeCopy a s q) (go : emitCrypto a.b q = true)
    (ok : copyAligned a.b q (payloadStart a.b q)) :
    ∃ t, Route engine os.profile a.b (copyChildren a rest) (alignedTrace rest.Log a q) s t ∧
      AfterCopy a t q ∧ (copyEvents a q (payloadStart a.b q)).length ≤ 7 * sendCount a.b q + 9 := by
  have act := before.active
  obtain ⟨m,bank,view⟩ := before.state
  obtain ⟨call,arr⟩ := launch .cryptoCopy e act bank
  have link : resume a.b .cryptoCopy = continuation (a.calls (copySite os.profile)) := resume_eq e _
  have value := arr.bank.value 208 (sendWord a.b q) (.tail _ (.head _))
  have room := payloadRoomOf go
  let u := invoke a.b .cryptoCopy s
  have live : AtCopy a q (payloadStart a.b q) u := by
    refine ⟨arr.frame,room,ok,?_,arr.pc,arr.live,arr.sp,before.dst,
      before.src,before.count,arr.link.trans link⟩
    cases os <;> exact value
  obtain ⟨t,run,post⟩ := live.run e z rest
  have active := copyBack e act live post
  have result : Moved a.b q (payloadStart a.b q) (bytes u.mem) (bytes t.mem) :=
    moved (byteAtAddress _) (byteAtAddress _) post.memory
  have wrote := result.placed room e.geometry (room.view e.geometry e.ownership arr.bank view)
  have enough : a.b.start + (headerState a.b q).app.wire.length + (payloadBytes a.b q (bytes a.initial.mem)).length ≤ 1184 := by
    rw [headerLength,room.length];exact room.fit
  exact ⟨t,.append (.block call (callScope e .cryptoCopy)) run,
    ⟨active,arr.bank.extendView e.geometry view enough (by rw [headerLength];exact wrote)⟩,post.bound⟩

end Quic.FramesOut.ARM64
