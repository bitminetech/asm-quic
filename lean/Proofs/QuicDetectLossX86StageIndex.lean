import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86Work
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

def stageIndexTrace (p : Buffers) : List Event :=
  [⟨addr p.entry 309,5,[(.write,frame p+32,8)]⟩]

theorem stageIndex_run (e : Loaded l a) (targets : Targets (buffers a))
    {i : Nat} (h : Scanning a s i 309) (idx : s.regs.rdi = BitVec.ofNat 64 i) :
    ∃ t, Steps (buffers a).entry (stageIndexTrace (buffers a)) s t ∧ Scanning a t i 314 ∧
      getWork (buffers a) t.mem 0 = BitVec.ofNat 64 i := by
  let p := buffers a
  let val := BitVec.ofNat 64 i
  have same : View p (arena a s) (arena a s) := fun _ _ => rfl
  have image := h.toControl.image e
  have code := canonical_code e
  let t : Cpu := {s with mem := s.mem.writeSize .q (s.regs.rsp+32) s.regs.rdi,rip := addr p.entry 314}
  have path :=
    scalarStep (s := s) 309 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 309 ≠ 708) h)) (.stop t)
  have mem : t.mem = putWork p s.mem 0 val := by
    change s.mem.writeSize .q (s.regs.rsp+32) s.regs.rdi = _
    rw [h.sp,idx];rfl
  obtain ⟨ct,view,rd⟩ := Control.workStore (t := t) e h.toControl same 0 (by decide)
    val mem h.running h.sp h.fixed
  have keep (j : Nat) (fit : j+8 ≤ 120) (apart : 32+8 ≤ j ∨ j+8 ≤ 32) :
      t.mem.readSize .q (slot p j) = s.mem.readSize .q (slot p j) := by
    rw [mem]
    exact work_keep e.geometry _ 0 j (by decide) fit apart val
  refine ⟨t,?_,⟨ct,rfl,h.bound,h.progress.reframe view,
    h.base,
    h.index,
    h.connPtr,
    h.ptr,
    (keep 16 (by decide) (by decide)).trans h.number,
    h.delay,
    (keep 0 (by decide) (by decide)).trans h.cutoff,
    (keep 24 (by decide) (by decide)).trans h.latest,
    (keep 8 (by decide) (by decide)).trans h.cursor,
    (keep 80 (by decide) (by decide)).trans h.first,
    (keep 88 (by decide) (by decide)).trans h.last,
    (keep 96 (by decide) (by decide)).trans h.span,
    (keep 64 (by decide) (by decide)).trans h.history,
    (keep 72 (by decide) (by decide)).trans h.remaining⟩,rd⟩
  simpa only [stageIndexTrace,observe,h.sp] using path

end Quic.DetectLoss.Machine.X86_64
