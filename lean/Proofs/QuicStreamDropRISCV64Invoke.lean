import Proofs.QuicStreamDropRISCV64Send
import Proofs.QuicStreamDropLink
import Expected.QuicStreamDropRISCV64Access
import Proofs.QuicStreamDropRxRISCV64

noncomputable section
namespace Quic.StreamDrop.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamDrop.Registered

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
variable {l : Load .linuxRV} {a : Invocation} {p : Buffers} {s t : RAMMachine} {m : Bytes}




variable {d : Links .linuxRV}

set_option maxHeartbeats 3200000
set_option maxRecDepth 22000

def childArgs (a : Invocation) (d : Links .linuxRV) (s : RAMMachine) :
    StreamDropRx.Registered.Buffers :=
  ⟨d.receiver.actualEntry,d.release.actualEntry,reg s .x10, reg s .x11, reg s .x2, reg s .x1,a.extent⟩

def childCall (a : Invocation) (d : Links .linuxRV) (s : RAMMachine)
    (input : RX.Input (bytes a s) (childArgs a d s)) : StreamDropRx.RISCV64.Invocation :=
  ⟨s,d.receiver,d.release,a.extent,a.physical,a.footprint,input⟩

theorem establishChild (e : Loaded l a) (access : Access l a d)
    (pc : s.regs.get? .PC = some (l.actualEntry+128))
    (link : s.regs.get? .x1 = some (address (buffers a).entry 82))
    (ctl : Control a s) (arg0 : s.regs.get? .x10 = some (buffers a).state)
    (arg1 : s.regs.get? .x11 = some (nestedOffset (buffers a)))
    (input : RX.Input (bytes a s) (childArgs a d s)) :
    childArgs a d s = receiveBuffers .linuxRV (buffers a) ∧
    StreamDropRx.RISCV64.Loaded d.receiver (childCall a d s input) := by
  let p := buffers a
  let q := receiveBuffers .linuxRV p
  let c := childCall a d s input
  have room := access.dispatch.room
  have loaded := access.dispatch.resolved
  have heap : d.release.actualEntry = p.heapEntry := loaded.actualHeap
  obtain ⟨dest,ret⟩ := loaded.targets (buffer_entry e) e.incoming.1
  have sp : s.regs.get? .x2 = some (frame p) := ctl.sp
  have eq : childArgs a d s = q := by
    unfold childArgs reg
    have ofst : nestedOffset p = p.sp - 16 := by
      change p.sp - 32 + 16 = _; bv_omega
    rw [arg0,arg1,sp,link,dest,heap,show nestedOffset (buffers a) = p.sp - 16 from ofst]
    rfl
  have coords : StreamDropRx.RISCV64.buffers c = q := eq
  refine ⟨eq,?_⟩
  have carry (u : RAMMachine) (h : StreamDropRx.RISCV64.CallFrame c u) : CallFrame a u :=
    ctl.call.transport (fun r keep n1 n2 => h.keep r keep n1 n2)
      h.2 h.retains h.present.1 h.present.2
  have same : ∀ v, (q.code .linuxRV).Contains v →
      mappedRead a.physical s v = mappedRead a.physical a.initial v := by
    intro v hit
    unfold mappedRead
    rw [← ctl.call.2 _ (access.protectedCode v hit)]
    rfl
  change StreamDropRx.RISCV64.Loaded d.receiver c
  refine ⟨rfl,?_,?_,?_,loaded.heap,?_,?_,?_,⟨access.codeAligned,?_⟩,access.returnAligned,
    ?_,?_,?_,fun u h => e.live _ (carry u h),fun u h => e.translation _ (carry u h),
    fun u h => access.receiverFetch _ (carry u h),?_,?_,?_,?_,?_,?_⟩
  · rw [dest,buffer_entry e]; exact pc
  · change s.regs.get? .x1 = some (continuation d.receiver)
    rw [ret]; exact link
  · intro r hit
    change (s.regs.get? r).isSome
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl | rfl | rfl <;> simp [sp,arg0,arg1]
  · rw [coords]
    exact access.dispatch.window.transport (fun v hit => keptRead e ctl.call v (Or.inl hit))
  · rw [coords];exact room.child
  · rw [coords];exact room.aligned
  · change d.release.actualEntry.toNat % 4 = 0
    rw [heap]; exact e.codeAligned.2
  · intro i hi
    refine (same _ ?_).trans (access.receiverCode i hi)
    rw [dest];exact address_inside _ room.child.codeValid hi
  · intro i hi
    change mappedRead a.physical s (d.release.actualEntry + BitVec.ofNat 64 i) = _
    rw [heap]
    exact (keptRead e ctl.call _ (Or.inr (address_inside _ e.geometry.heapCodeValid hi))).trans
      (e.calleeCode i hi)
  · intro v hit
    rw [coords] at hit
    exact hit.elim (access.protectedCode v) (fun h => e.codeProtected v (Or.inr h))
  · intro u h off site
    change InitialFetchGranules (mapping a u) u (d.release.actualEntry + BitVec.ofNat 64 off) _ _
    rw [heap]
    exact e.calleeFetch _ (carry u h) off site
  · intro v w n ok; rw [coords] at ok;exact access.writeInjective v w n ok
  · intro v n ok; rw [coords] at ok;exact access.writeLinear v n ok
  · intro v n ok; rw [coords] at ok;exact access.writesApart v n ok
  · intro u h v n ok; rw [coords] at ok;exact access.loads _ (carry u h) v n ok
  · intro u h v n ok; rw [coords] at ok;exact access.stores _ (carry u h) v n ok

end Quic.StreamDrop.RISCV64
