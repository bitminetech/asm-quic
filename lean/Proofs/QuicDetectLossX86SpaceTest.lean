import Proofs.QuicDetectLossEligibility
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86DeadSlot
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

open Quic.HeapFree.X86_64 (logic cmp comparison_zero)

def spaceTestTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 358,3,[]⟩,⟨addr p.entry 361,4,[]⟩,⟨addr p.entry 365,6,[]⟩,
   ⟨addr p.entry 371,3,[]⟩,⟨addr p.entry 374,2,[]⟩]

theorem spaceTest_run (e : Loaded l a) (targets : Targets (buffers a)) (valid : a.input.x.space ≤ 2)
    {pkt : Packet} (live : item.live = some pkt) (h : Visiting a s i item 358) (info : s.regs.rcx = infoW a.input item) :
    ∃ t, Steps (buffers a).entry (spaceTestTrace (buffers a)) s t ∧
      Visiting a t i item (if pkt.space ≠ a.input.x.space then 291 else 376) ∧ t.regs.rcx = infoW a.input item := by
  let p := buffers a
  have field := (a.input.packetValues valid h.atSlot live).1
  have target : (space a).toNat = a.input.x.space := a.input.space_nat
  have same : spaceBits (infoW a.input item) = space a ↔ pkt.space = a.input.x.space := by
    rw [← field,← target];exact ⟨fun h => congrArg BitVec.toNat h,BitVec.eq_of_toNat_eq⟩
  let u : Cpu := {s with regs := {s.regs with rdx := s.regs.rcx},rip := addr p.entry 361}
  let v : Cpu := {shift16 u .rdx .shr with rip := addr p.entry 365}
  let bits := v.regs.rdx &&& 255
  let w : Cpu := {logic v .d bits with regs := {v.regs with rdx := bits},rip := addr p.entry 371}
  let y : Cpu := {cmp w .q w.regs.rdx w.regs.rbp with rip := addr p.entry 374}
  let t : Cpu := {y with rip := addr p.entry (if !y.flags.zf then 291 else 376)}
  have image := h.toControl.image e
  have code := canonical_code e
  have path : Steps p.entry (spaceTestTrace p) s t :=
    scalarStep (s := s) 358 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 358 ≠ 708) h))
      (scalarStep (s := u) 361 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 361 ≠ 708) h))
        (scalarStep (s := v) 365 (by decide) image rfl h.running code
          targets.space targets.record targets.retire targets.congestion targets.persistent
          (fun h => False.elim ((by decide : 365 ≠ 708) h))
          (scalarStep (s := w) 371 (by decide) image rfl h.running code
            targets.space targets.record targets.retire targets.congestion targets.persistent
            (fun h => False.elim ((by decide : 371 ≠ 708) h))
            (scalarStep (s := y) 374 (by decide) image rfl h.running code
              targets.space targets.record targets.retire targets.congestion targets.persistent
              (fun h => False.elim ((by decide : 374 ≠ 708) h)) (.stop t)))))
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
    h.record⟩,info⟩
  have flag : y.flags.zf = decide (spaceBits (infoW a.input item) = space a) := by
    change (cmp w .q (spaceBits s.regs.rcx) s.regs.rbp).flags.zf = _
    rw [comparison_zero,info,h.index]
  change addr p.entry (if !y.flags.zf then 291 else 376) = _
  simp [flag,same,p]

end Quic.DetectLoss.Machine.X86_64
