import Proofs.QuicFramesOutX86CopyBack
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.X86_64
open X86
open Quic.Baseline Quic.FramesOut.Registered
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

variable {q : Quic.FramesOut.State}


def payloadEnd (b : Buffers) (q : Quic.FramesOut.State) := payloadStart b q + sendCount b q

def copySlots (a : Invocation os) (q : Quic.FramesOut.State) :=
  (152,a.b.atByte (payloadEnd a.b q))::(144,sendWord a.b q)::cryptoSlots a q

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

structure BeforeCopy (a : Invocation os) (s : Cpu) (q : Quic.FramesOut.State) : Prop where
  active : Active a s 926 (sizeCursor a.b q)
  dst : s.regs.rdi = (a.b.atByte (payloadStart a.b q))
  src : s.regs.rsi = (sourceAt a.b q)
  count : s.regs.rdx = (cell os.profile a.b (countSlot os.profile))
  state : ∃ m, Installed os.profile a.b m (bytes s.mem) (copySlots a q) ∧
    DataView os.profile a.b (bytes a.initial.mem) m (headerState a.b q)

structure AfterCopy (a : Invocation os) (t : Cpu) (q : Quic.FramesOut.State) : Prop where
  active : Active a t 931 (sizeCursor a.b q)
  state : ∃ m, Installed os.profile a.b m (bytes t.mem) (copySlots a q) ∧
    DataView os.profile a.b (bytes a.initial.mem) m (payloadState a q)

noncomputable def alignedTrace (α : Type) (a : Invocation os) (q : Quic.FramesOut.State) :
    List (Observation (Sum CopyLog α)) :=
  [.step (callEvent os.profile a.b .cryptoCopy)] ++
    [.nested .copy (.inl (copyEvents a q (payloadStart a.b q)))]

theorem throughCopyCall (e : Loaded l a) (z : CopyImage a) (rest : Children Cpu)
    (before : BeforeCopy a s q) (go : emitCrypto a.b q = true)
    (ok : copyAligned a.b q (payloadStart a.b q)) :
    ∃ t, Route engine os.profile a.b (copyChildren a rest) (alignedTrace rest.Log a q) s t ∧
      AfterCopy a t q ∧ (copyEvents a q (payloadStart a.b q)).length ≤ 7 * sendCount a.b q + 9 := by
  have act := before.active
  obtain ⟨m,bank,view⟩ := before.state
  have dest : canonical (a.b.child .copy) = true := by
    apply (z.executable _ _).2
    simp [copyCode,Region.Contains]
    cases os <;> decide
  obtain ⟨call,arr⟩ := launch .cryptoCopy e act bank dest
  have link : resume a.b .cryptoCopy = continuation (a.calls (copySite os.profile)) := resume_eq e _
  have value := arr.bank.value 144 (sendWord a.b q) (.tail _ (.head _))
  have room := payloadRoomOf go
  let u := invoke a.b .cryptoCopy s
  have live : AtCopy a q (payloadStart a.b q) u := by
    refine ⟨arr.frame,room,ok,?_,arr.pc,arr.live,arr.direction,arr.sp,before.dst,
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

end Quic.FramesOut.X86_64
