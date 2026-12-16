import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86Scanning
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

open Quic.HeapFree.X86_64 (cmp comparison_carry)

def scanTestTrace (p : Buffers) (c : Address) : List Event :=
  [⟨addr p.entry 291,5,[(.read,frame p+8,8)]⟩,⟨addr p.entry 296,7,[(.read,c+2216,8)]⟩,
   ⟨addr p.entry 303,6,[]⟩]

theorem scanTest_run (e : Loaded l a) (targets : Targets (buffers a)) (valid : a.input.x.space ≤ 2)
    {i : Nat} (h : Scanning a s i 291) :
    ∃ t, Steps (buffers a).entry (scanTestTrace (buffers a) (connection a)) s t ∧
      Scanning a t i (if a.input.x.occupied.length ≤ i then 636 else 309) ∧ t.regs.rdi = BitVec.ofNat 64 i := by
  let p := buffers a
  have f : Field p (connection a+2216) (a.input.c+2216) :=
    a.input.connField 2216 (by decide) (by decide)
  have same : View (buffers a) (arena a s) (arena a s) := fun _ _ => rfl
  have fits := a.input.indexFits valid h.bound
  let u : Cpu := {s with regs := {s.regs with rdi := s.mem.readSize .q (s.regs.rsp+8)},rip := addr p.entry 296}
  let v : Cpu := {cmp u .q u.regs.rdi (u.mem.readSize .q (u.regs.rbx+2216)) with rip := addr p.entry 303}
  let t : Cpu := {v with rip := addr p.entry (if !v.flags.cf then 636 else 309)}
  have image := h.toControl.image e
  have code := canonical_code e
  have path :=
    scalarStep (s := s) 291 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 291 ≠ 708) h))
      (scalarStep (s := u) 296 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 296 ≠ 708) h))
        (scalarStep (s := v) 303 (by decide) image rfl h.running code
          targets.space targets.record targets.retire targets.congestion targets.persistent
          (fun h => False.elim ((by decide : 303 ≠ 708) h)) (.stop t)))
  have ptr : u.regs.rbx = connection a := h.connPtr
  have index : u.regs.rdi = BitVec.ofNat 64 i := by
    change s.mem.readSize .q (s.regs.rsp+8) = _
    rw [h.sp];exact h.cursor
  have count : (u.mem.readSize .q (u.regs.rbx+2216)).toNat = a.input.x.occupied.length := by
    change (s.mem.readSize .q (s.regs.rbx+2216)).toNat = _
    rw [h.connPtr,prior_word same e f];exact h.count valid
  refine ⟨t,?_,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,?_,h.bound,h.progress,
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
    h.remaining⟩,index⟩
  · simpa only [scanTestTrace,observe,h.sp,ptr] using path
  · have carry : v.flags.cf = decide (i < a.input.x.occupied.length) := by
      change (cmp u .q u.regs.rdi (u.mem.readSize .q (u.regs.rbx+2216))).flags.cf = _
      rw [comparison_carry,count,index,fits]
    change addr p.entry (if !v.flags.cf then 636 else 309) = _
    simp [carry,p]

end Quic.DetectLoss.Machine.X86_64
