import Proofs.QuicDetectLossSlotFields
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86RecordFound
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

def slotPtrTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 332,5,[(.read,frame p+40,8)]⟩,⟨addr p.entry 337,3,[]⟩]

theorem slotPtr_run (e : Loaded l a) (targets : Targets (buffers a))
    (h : Scanning a s i 332) (word : getWork (buffers a) s.mem 8 = BitVec.ofNat 64 item.offset) :
    ∃ t, Steps (buffers a).entry (slotPtrTrace (buffers a)) s t ∧ Scanning a t i 340 ∧
      t.regs.rax = slotPtr (buffers a) item := by
  let p := buffers a
  let u : Cpu := {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rsp+40)},rip := addr p.entry 337}
  let t : Cpu := {u with regs := {u.regs with rax := u.regs.rax+u.regs.r15}, flags := Flags.add .q u.regs.rax u.regs.r15 u.flags,rip := addr p.entry 340}
  have image := h.toControl.image e
  have code := canonical_code e
  have path :=
    scalarStep (s := s) 332 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 332 ≠ 708) h))
      (scalarStep (s := u) 337 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 337 ≠ 708) h)) (.stop t))
  refine ⟨t,?_,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,rfl,h.bound,h.progress,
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
    h.remaining⟩,?_⟩
  · simpa only [slotPtrTrace,observe,h.sp] using path
  · change s.mem.readSize .q (s.regs.rsp+40) + s.regs.r15 = _
    rw [h.sp,h.base,BitVec.add_comm];exact congrArg ((buffers a).state + ·) word

end Quic.DetectLoss.Machine.X86_64
