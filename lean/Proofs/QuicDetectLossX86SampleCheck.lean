import Proofs.QuicDetectLossFirstSample
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86PacketBits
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

open Quic.HeapFree.X86_64 (cmp comparison_zero comparison_carry)

def sampleCheckTrace (p : Buffers) (c : Address) : List Event :=
  [⟨addr p.entry 473,7,[(.read,c+2288,8)]⟩,⟨addr p.entry 480,2,[]⟩]

theorem sampleCheck_run (e : Loaded l a) (targets : Targets (buffers a)) (valid : a.input.x.space ≤ 2)
    {pkt : Packet} (live : item.live = some pkt)
    (h : Tracking a s i item 473 q) (time : s.regs.r8 = packetTimeW a.input item) :
    ∃ t, Steps (buffers a).entry (sampleCheckTrace (buffers a) (connection a)) s t ∧
      Tracking a t i item (if a.input.x.firstRTT.any (· < pkt.timeSent) = false then 590 else 482) q ∧
      t.regs.r8 = packetTimeW a.input item := by
  let p := buffers a
  have f : Field p (connection a+2288) (a.input.c+2288) :=
    a.input.connField 2288 (by decide) (by decide)
  have same : View p (arena a s) (arena a s) := fun _ _ => rfl
  have value := Progress.firstSampleWord (a := a.input) h.progress valid
  have early := a.input.afterFirstSample valid h.atSlot live
  let u : Cpu := {cmp s .q s.regs.r8 (s.mem.readSize .q (s.regs.rbx+2288)) with rip := addr p.entry 480}
  let t : Cpu := {u with rip := addr p.entry (if u.flags.cf || u.flags.zf then 590 else 482)}
  have image := h.toControl.image e
  have code := canonical_code e
  have path :=
    scalarStep (s := s) 473 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 473 ≠ 708) h))
      (scalarStep (s := u) 480 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 480 ≠ 708) h)) (.stop t))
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
    h.record⟩,time⟩
  · simpa only [sampleCheckTrace,observe,h.connPtr] using path
  · have first : s.mem.readSize .q (s.regs.rbx+2288) = firstW a.input := by
      rw [h.connPtr];exact (prior_word same e f).trans value
    have flag : (u.flags.cf || u.flags.zf) = true ↔
        (packetTimeW a.input item).toNat ≤ (firstW a.input).toNat := by
      change ((cmp s .q s.regs.r8 (s.mem.readSize .q (s.regs.rbx+2288))).flags.cf ||
        (cmp s .q s.regs.r8 (s.mem.readSize .q (s.regs.rbx+2288))).flags.zf) = true ↔ _
      rw [comparison_zero,comparison_carry,time,first]
      have eq (x y : Address) : x = y ↔ x.toNat = y.toNat :=
        ⟨fun h => congrArg BitVec.toNat h,BitVec.eq_of_toNat_eq⟩
      simp only [Bool.or_eq_true,decide_eq_true_eq,eq];omega
    change addr p.entry (if u.flags.cf || u.flags.zf then 590 else 482) = _
    simp only [flag,early,p]

end Quic.DetectLoss.Machine.X86_64
