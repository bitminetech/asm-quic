import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86FlightBit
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

variable {q : List HistoryEntry × Option SpanSweep}

open Quic.HeapFree.X86_64 (logic)

def elicitingBitTrace (p : Buffers) : List Event := [⟨addr p.entry 468,3,[]⟩,⟨addr p.entry 471,2,[]⟩]

theorem elicitingBit_run (e : Loaded l a) (targets : Targets (buffers a)) (valid : a.input.x.space ≤ 2)
    {pkt : Packet} (live : item.live = some pkt) (h : Tracking a s i item 468 q)
    (bits : s.regs.rcx = flagsW a.input item) (time : s.regs.r8 = packetTimeW a.input item) :
    ∃ t, Steps (buffers a).entry (elicitingBitTrace (buffers a)) s t ∧
      Tracking a t i item (if pkt.ackEliciting = false then 590 else 473) q ∧
      t.regs.rcx = flagsW a.input item ∧ t.regs.r8 = packetTimeW a.input item := by
  let p := buffers a
  have bit := (a.input.packetFlags valid h.atSlot live).2
  have zero : flagsW a.input item &&& 2 = 0 ↔ pkt.ackEliciting = false := by
    rw [← bit];simp [bne]
  let u : Cpu := {logic s .b (s.regs.rcx &&& 2) with rip := addr p.entry 471}
  let t : Cpu := {u with rip := addr p.entry (if u.flags.zf then 590 else 473)}
  have image := h.toControl.image e
  have code := canonical_code e
  have path : Steps p.entry (elicitingBitTrace p) s t :=
    scalarStep (s := s) 468 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 468 ≠ 708) h))
      (scalarStep (s := u) 471 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 471 ≠ 708) h)) (.stop t))
  refine ⟨t,path,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,?_,h.atSlot,h.progress,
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
    h.record⟩,bits,time⟩
  have z : (!u.flags.zf) = pkt.ackEliciting := by
    rw [← bit]
    change (!(Flags.logic .b (s.regs.rcx &&& 2) s.undefBit.1 s.flags).zf) = _
    rw [bits]
    simp [Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,bne,BitVec.and_assoc]
  change addr p.entry (if u.flags.zf then 590 else 473) = _
  rw [← z];cases u.flags.zf <;> rfl

end Quic.DetectLoss.Machine.X86_64
