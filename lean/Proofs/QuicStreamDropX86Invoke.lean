import Proofs.QuicStreamDropX86Send
import Proofs.QuicStreamDropLink
import Expected.QuicStreamDropX86Access
import Proofs.QuicStreamDropRxX86

namespace Quic.StreamDrop.X86_64

open X86 Quic.Baseline Quic.StreamDrop.Registered
open Quic.HeapAlloc (readLE Write Heap Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapAlloc.Registered (offset_in offset_nat)
open Quic.HeapFree.X86_64 (ambient preserved)
open Quic.Put24.Contract (Load)

set_option maxHeartbeats 2600000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false


variable {os : OS} {l : Load os.profile} {a : Invocation os} {s : Cpu}


variable {d : Links os.profile}

set_option maxHeartbeats 3200000
set_option maxRecDepth 22000

def childArgs (a : Invocation os) (d : Links os.profile) (s : Cpu) :
    StreamDropRx.Registered.Buffers :=
  ⟨d.receiver.actualEntry,d.release.actualEntry,s.regs.rdi, s.regs.rsi, s.regs.rsp, s.mem.readSize .q s.regs.rsp,a.extent⟩

def childCall (a : Invocation os) (d : Links os.profile) (s : Cpu)
    (input : RX.Input (bytes s.mem) (childArgs a d s)) : StreamDropRx.X86_64.Invocation os :=
  ⟨s,d.receiver,d.release,a.extent,a.readable,a.writable,a.executable,input⟩

theorem establishChild (e : Loaded l a) (access : Access l a d)
    (pc : s.rip = (buffers a).entry + 128) (sp : s.regs.rsp = frame (buffers a))
    (live : s.ms = none) (env : ambient s = ambient a.initial)
    (memory : MemoryFrame (allowed os (buffers a)) a.initial.mem s.mem)
    (arg0 : s.regs.rdi = (buffers a).state) (arg1 : s.regs.rsi = nestedOffset (buffers a))
    (link : s.mem.readSize .q s.regs.rsp = (buffers a).entry + 113)
    (input : RX.Input (bytes s.mem) (childArgs a d s)) :
    childArgs a d s = receiveBuffers os.profile (buffers a) ∧
    StreamDropRx.X86_64.Loaded d.receiver (childCall a d s input) := by
  let p := buffers a
  let q := receiveBuffers os.profile p
  let c := childCall a d s input
  have room := access.dispatch.room
  have loaded := access.dispatch.resolved
  have heap : d.release.actualEntry = p.heapEntry := loaded.actualHeap
  obtain ⟨dest,ret⟩ := loaded.targets (buffer_entry e) e.incoming.1
  have eq : childArgs a d s = q := by
    unfold childArgs
    rw [arg0,arg1,link,sp,dest,heap]

    have ofst : nestedOffset (buffers a) = p.sp - rxWord os.profile := by
      cases os <;> change nestedOffset p = p.sp - 8 <;> unfold nestedOffset frame <;> bv_omega
    rw [ofst]
    cases os <;> rfl
  have coords : StreamDropRx.X86_64.buffers c = q := eq
  refine ⟨eq,?_⟩
  have ha : d.receiver.actualEntry = p.entry + 128 := by rw [dest];cases os <;> rfl
  have hr : continuation d.receiver = p.entry + 113 := by rw [ret];cases os <;> rfl
  change StreamDropRx.X86_64.Loaded d.receiver c
  refine ⟨rfl,pc.trans ha.symm,live,loaded.heap,?_,?_,?_,?_,?_,?_,?_,?_,access.canonicalReturn,?_,?_⟩
  · rw [coords]
    exact access.dispatch.window.transport fun v hit => memory v (e.geometry.codeSafe v hit)
  · rw [coords]
    change q.ret = continuation d.receiver
    rw [ret]; rfl
  · apply memory.image access.receiverCode
    intro i fit
    apply room.codeSafe
    rw [dest]
    apply address_inside _ room.child.codeValid
    change i < (q.code os.profile).size
    cases os <;> exact fit
  · change Quic.HeapFree.X86_64.HasImage d.release.actualEntry s.mem
    rw [heap]
    exact fun i hi => (memory _ (callee_outside e.geometry i hi)).trans (e.calleeImage i hi)
  · rw [coords];exact room.child
  · change s.regs.rsp.toNat % 16 = 8
    rw [sp]
    exact frame_mod e.geometry e.stackAligned
  · exact (congrArg Prod.fst env).trans e.directionClear
  · intro v h
    rw [coords] at h
    exact access.codeExecutable v h
  · intro v h
    rw [coords] at h
    exact access.readable v h
  · intro v h
    rw [coords] at h
    exact access.writable v h

end Quic.StreamDrop.X86_64
