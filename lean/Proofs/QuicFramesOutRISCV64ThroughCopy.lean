import Proofs.QuicFramesOutRISCV64CopyBack
import Proofs.QuicFramesOutRISCV64MoveUtil
import Proofs.QuicFramesOutCryptoPlan

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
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

variable {q : Quic.FramesOut.State}


def payloadEnd (b : Buffers) (q : Quic.FramesOut.State) := payloadStart b q + sendCount b q

def copySlots (a : Invocation) (q : Quic.FramesOut.State) :=
  (232,a.b.atByte (payloadEnd a.b q))::(224,sendWord a.b q)::cryptoSlots a q

def payloadState (a : Invocation) (q : Quic.FramesOut.State) :=
  extend (headerState a.b q) (payloadBytes a.b q (bytes a a.initial))

theorem payloadRoomOf (go : emitCrypto a.b q = true) :
    PayloadRoom a.b q (payloadStart a.b q) := by
  refine ⟨go,?_⟩
  unfold payloadStart
  rw [← Nat.add_assoc]
  exact pairRoom go

theorem payloadLength (go : emitCrypto a.b q = true) :
    (payloadState a q).app.wire.length = payloadEnd a.b q := by
  simp only [payloadState,extend,List.length_append,headerLength,(payloadRoomOf go).length,payloadEnd]

structure BeforeCopy (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (q : Quic.FramesOut.State) : Prop where
  active : Active l a s 696 (sizeCursor a.b q)
  dst : HasWord s 10 (a.b.atByte (payloadStart a.b q))
  src : HasWord s 11 (sourceAt a.b q)
  count : HasWord s 12 (cell .linuxRV a.b (countSlot .linuxRV))
  state : ∃ m, Installed .linuxRV a.b m (bytes a s) (copySlots a q) ∧
    DataView .linuxRV a.b (bytes a a.initial) m (headerState a.b q)

structure AfterCopy (l : Load .linuxRV) (a : Invocation) (t : RAMMachine) (q : Quic.FramesOut.State) : Prop where
  active : Active l a t 700 (sizeCursor a.b q)
  state : ∃ m, Installed .linuxRV a.b m (bytes a t) (copySlots a q) ∧
    DataView .linuxRV a.b (bytes a a.initial) m (payloadState a q)

noncomputable def alignedTrace (α : Type) (a : Invocation) (q : Quic.FramesOut.State) :
    List (Observation (Sum CopyLog α)) :=
  [.step (callEvent a.b .cryptoCopy)] ++
    [.nested .copy (.inl (copyEvents a q (payloadStart a.b q)))]

theorem throughCopyCall (e : Loaded l a) (z : CopyImage a) (rest : Children RAMMachine)
    (before : BeforeCopy l a s q) (go : emitCrypto a.b q = true)
    (ok : copyAligned a.b q (payloadStart a.b q)) :
    ∃ t, Route engine .linuxRV a.b (copyChildren a rest) (alignedTrace rest.Log a q) s t ∧
      AfterCopy l a t q ∧ (copyEvents a q (payloadStart a.b q)).length ≤ 7 * sendCount a.b q + 9 := by
  have act := before.active
  obtain ⟨m,bank,view⟩ := before.state
  obtain ⟨call,arr⟩ := launch .cryptoCopy e act bank z.aligned
  have link : resume a.b .cryptoCopy = continuation (a.calls (copySite .linuxRV)) := resume_eq e _
  have value := arr.bank.value 224 (sendWord a.b q) (.tail _ (.head _))
  have room := payloadRoomOf go
  let u := callStep l.actualEntry (callOffset .cryptoCopy) (a.b.child .copy) s
  have live : AtCopy a q (payloadStart a.b q) u := by
    refine ⟨arr.frame,room,ok,?_,arr.pc,arr.sp,before.dst.callKeep (by decide),
      before.src.callKeep (by decide),before.count.callKeep (by decide),arr.link.trans (congrArg some link)⟩
    exact value
  obtain ⟨t,run,post⟩ := live.run e z rest
  have active := copyBack e act live post
  have result : Moved a.b q (payloadStart a.b q) (bytes a u) (bytes a t) :=
    post.memory
  have wrote := result.placed room e.geometry (room.view e.geometry e.ownership arr.bank view)
  have enough : a.b.start + (headerState a.b q).app.wire.length + (payloadBytes a.b q (bytes a a.initial)).length ≤ 1184 := by
    rw [headerLength,room.length];exact room.fit
  exact ⟨t,.append (.block call (callScope e .cryptoCopy)) run,
    ⟨active,arr.bank.extendView e.geometry view enough (by rw [headerLength];exact wrote)⟩,post.bound⟩

end Quic.FramesOut.RISCV64
