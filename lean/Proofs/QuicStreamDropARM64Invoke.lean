import Proofs.QuicStreamDropARM64Send
import Proofs.QuicStreamDropLink
import Expected.QuicStreamDropARM64Access
import Proofs.QuicStreamDropRxARM64

namespace Quic.StreamDrop.ARM64

open Arm64 Quic.Baseline Quic.StreamDrop.Registered
open Quic.HeapAlloc (readLE Write)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc.Registered (offset_in)


open Quic.Put24.Contract (Load)
open Quic.HeapAlloc (Bytes)
set_option maxHeartbeats 2400000

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : State}
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : State}

variable {d : Links os.profile}

set_option maxHeartbeats 3200000
set_option maxRecDepth 22000

def childArgs (a : Invocation os) (d : Links os.profile) (s : State) :
    StreamDropRx.Registered.Buffers :=
  ⟨d.receiver.actualEntry,d.release.actualEntry,reg s 0, reg s 1, s.sp, reg s 30,a.extent⟩

def childCall (a : Invocation os) (d : Links os.profile) (s : State)
    (input : RX.Input (bytes s.mem) (childArgs a d s)) : StreamDropRx.ARM64.Invocation os :=
  ⟨s,d.receiver,d.release,a.extent,input⟩

theorem establishChild (e : Loaded l a) (access : Access l a d)
    (pc : s.pc = (buffers a).entry + 144) (ctl : Control a s)
    (arg0 : reg s 0 = (buffers a).state) (arg1 : reg s 1 = nestedOffset (buffers a))
    (link : reg s 30 = (buffers a).entry + 104)
    (input : RX.Input (bytes s.mem) (childArgs a d s)) :
    childArgs a d s = receiveBuffers os.profile (buffers a) ∧
    StreamDropRx.ARM64.Loaded d.receiver (childCall a d s input) := by
  let p := buffers a
  let q := receiveBuffers os.profile p
  let c := childCall a d s input
  have room := access.dispatch.room
  have loaded := access.dispatch.resolved
  have heap : d.release.actualEntry = p.heapEntry := loaded.actualHeap
  obtain ⟨dest,ret⟩ := loaded.targets (buffer_entry e) e.incoming.1
  have eq : childArgs a d s = q := by
    unfold childArgs
    rw [arg0,arg1,ctl.sp,link,dest,heap]
    change _ = receiveBuffers os.profile (buffers a)
    have ofst : nestedOffset (buffers a) = p.sp - rxWord os.profile := by
      cases os <;> change nestedOffset p = p.sp - 16 <;> unfold nestedOffset frame <;> bv_omega
    rw [ofst]
    cases os <;> rfl
  have coords : StreamDropRx.ARM64.buffers c = q := eq
  refine ⟨eq,?_⟩
  have frameEq : (buffers a).stackBase os.profile = frame p := by cases os <;> rfl
  have ha : d.receiver.actualEntry = p.entry + 144 := by rw [dest];cases os <;> rfl
  have hr : continuation d.receiver = p.entry + 104 := by rw [ret];cases os <;> rfl
  have rxFrame : StreamDropRx.ARM64.MemoryFrame (allowed os p) a.initial.mem s.mem :=
    ⟨ctl.memory.outside,ctl.memory.perm,ctl.memory.readable⟩
  change StreamDropRx.ARM64.Loaded d.receiver c
  refine ⟨rfl,pc.trans ha.symm,ctl.live,loaded.heap,?_,link.trans hr.symm,?_,?_,?_,?_,?_,?_⟩
  · rw [coords]
    exact access.dispatch.window.transport fun v hit =>
      ctl.memory.outside v (e.geometry.codeSafe v hit)
  · apply rxFrame.wrapper access.receiverCode
    intro i fit
    apply room.codeSafe
    rw [dest]
    apply address_inside _ room.child.codeValid
    change i < (q.code os.profile).size
    rw [StreamDropRx.ARM64.code_size]; exact fit
  · change Quic.HeapFree.ARM64.HasImage d.release.actualEntry s.mem
    rw [heap]
    exact ctl.calleeImage e
  · rw [coords];exact room.child
  · change s.sp.toNat % 16 = 0
    rw [ctl.sp]
    exact frame_mod e.geometry e.stackAligned
  · intro v n h
    rw [coords] at h
    exact ctl.memory.readable v n (access.readable v n h)
  · intro v n h
    rw [coords] at h
    change s.mem.canWrite v n = true
    rw [ctl.memory.writeable]
    exact access.writable v n h

end Quic.StreamDrop.ARM64
