import Proofs.QuicDetectLossX86ReadTime
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86ReadNumber
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {i off : Nat} {item : Expected.Slot}

open Quic.HeapFree.X86_64 (cmp)

def numberTestTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 379,5,[(.read,frame p+16,8)]⟩,⟨addr p.entry 384,2,[]⟩]

theorem numberTest_run (e : Loaded l a) (targets : Targets (buffers a)) (valid : a.input.x.space ≤ 2)
    {pkt : Packet} (live : item.live = some pkt) {ack : Nat} (someAck : a.input.x.largestAcked = some ack)
    (h : Visiting a s i item 379) (info : s.regs.rcx = infoW a.input item) (pn : s.regs.rdx = packetNumberW a.input item) :
    ∃ t, Steps (buffers a).entry (numberTestTrace (buffers a)) s t ∧
      Visiting a t i item (if ack < pkt.number then 291 else 386) ∧ t.regs.rcx = infoW a.input item ∧
      t.regs.rdx = packetNumberW a.input item := by
  let p := buffers a
  have high : (largest a).toNat = ack := a.input.ackValue valid someAck
  have key := (a.input.packetValues valid h.atSlot live).2.1
  let u : Cpu := {cmp s .q s.regs.rdx (s.mem.readSize .q (s.regs.rsp+16)) with rip := addr p.entry 384}
  let t : Cpu := {u with rip := addr p.entry (if !u.flags.cf && !u.flags.zf then 291 else 386)}
  have image := h.toControl.image e
  have code := canonical_code e
  have path :=
    scalarStep (s := s) 379 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 379 ≠ 708) h))
      (scalarStep (s := u) 384 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 384 ≠ 708) h)) (.stop t))
  refine ⟨t,?_,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,?_,h.atSlot,h.progress,
    h.base,
    h.index,
    h.connPtr,
    h.ptr,
    h.number,
    h.delay,
    h.cutoff,
    h.latest,
    h.cursor,
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    h.record⟩,info,pn⟩
  · simpa only [numberTestTrace,observe,h.sp] using path
  · have st : s.mem.readSize .q (s.regs.rsp+16) = largest a := by rw [h.sp];exact h.number
    have flag : (!u.flags.cf && !u.flags.zf) = true ↔ ack < pkt.number := by
      exact (above s s.regs.rdx (s.mem.readSize .q (s.regs.rsp+16))).trans (by rw [pn,st,key,high])
    change addr p.entry (if !u.flags.cf && !u.flags.zf then 291 else 386) = _
    simp only [flag,p]

end Quic.DetectLoss.Machine.X86_64
