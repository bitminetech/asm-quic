import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86Tracking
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

def flightBitTrace (p : Buffers) : List Event := [⟨addr p.entry 451,3,[]⟩,⟨addr p.entry 454,2,[]⟩]

theorem flightBit_run (e : Loaded l a) (targets : Targets (buffers a)) (valid : a.input.x.space ≤ 2)
    {pkt : Packet} (live : item.live = some pkt) (h : Visiting a s i item 451)
    (bits : s.regs.rcx = flagsW a.input item) (time : s.regs.r8 = packetTimeW a.input item) :
    ∃ t, Steps (buffers a).entry (flightBitTrace (buffers a)) s t ∧
      Visiting a t i item (if pkt.inFlight = false then 468 else 456) ∧
      t.regs.rcx = flagsW a.input item ∧ t.regs.r8 = packetTimeW a.input item := by
  let p := buffers a
  have bit := (a.input.packetFlags valid h.atSlot live).1
  have zero : flagsW a.input item &&& 4 = 0 ↔ pkt.inFlight = false := by
    rw [← bit];simp [bne]
  let u : Cpu := {logic s .b (s.regs.rcx &&& 4) with rip := addr p.entry 454}
  let t : Cpu := {u with rip := addr p.entry (if u.flags.zf then 468 else 456)}
  have image := h.toControl.image e
  have code := canonical_code e
  have path : Steps p.entry (flightBitTrace p) s t :=
    scalarStep (s := s) 451 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 451 ≠ 708) h))
      (scalarStep (s := u) 454 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 454 ≠ 708) h)) (.stop t))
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
  have z : (!u.flags.zf) = pkt.inFlight := by
    rw [← bit]
    change (!(Flags.logic .b (s.regs.rcx &&& 4) s.undefBit.1 s.flags).zf) = _
    rw [bits]
    simp [Flags.logic,Flags.fromResult,Value.isZero,Value.trunc,Size.mask,bne,BitVec.and_assoc]
  change addr p.entry (if u.flags.zf then 468 else 456) = _
  rw [← z];cases u.flags.zf <;> rfl

end Quic.DetectLoss.Machine.X86_64
