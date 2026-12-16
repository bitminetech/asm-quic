import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86RingWords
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

structure Counted (a : Invocation os) (s : Cpu) : Prop extends ClockState a s 280 where
  delay : s.regs.r13 = delayW a.input.x
  trailer : s.regs.rax = trailerPtr (buffers a) a.input.ring
  cutoff : s.mem.readSize .q (slot (buffers a) 0) = cutoffW a.input.x
  latest : s.mem.readSize .q (slot (buffers a) 24) = 0
  cursor : s.mem.readSize .q (slot (buffers a) 8) = 0
  first : s.mem.readSize .q (slot (buffers a) 80) = 0
  last : s.mem.readSize .q (slot (buffers a) 88) = 0
  span : s.mem.readSize .q (slot (buffers a) 96) = 0
  remaining : s.mem.readSize .q (slot (buffers a) 72) = BitVec.ofNat 64 a.input.x.history.length

def trailerAtTrace (p : Buffers) (ptr : Address) : List Event :=
  [⟨addr p.entry 271,4,[(.read,ptr+16,8)]⟩,⟨addr p.entry 275,5,[(.write,frame p+72,8)]⟩]

theorem trailerAt_run (e : Loaded l a) (targets : Targets (buffers a))
    (valid : a.input.x.space ≤ 2) (ne : a.input.x.occupied ≠ []) (h : RingWords a s) :
    ∃ t, Steps (buffers a).entry (trailerAtTrace (buffers a) (trailerPtr (buffers a) a.input.ring)) s t ∧
      Counted a t := by
  let p := buffers a
  let count := BitVec.ofNat 64 a.input.x.history.length
  have image := h.toControl.image e
  have code := canonical_code e
  let u : Cpu := {s with regs := {s.regs with rcx := s.mem.readSize .q (s.regs.rax+16)}, rip := addr p.entry 275}
  let t : Cpu := {u with mem := s.mem.writeSize .q (u.regs.rsp+72) u.regs.rcx, rip := addr p.entry 280}
  have path :=
    scalarStep (s := s) 271 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 271 ≠ 708) h))
      (scalarStep (s := u) 275 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 275 ≠ 708) h)) (.stop t))
  have num : u.regs.rcx = count := by
    change s.mem.readSize .q (s.regs.rax+16) = _
    rw [h.trailer]
    exact (prior_word h.view e (a.input.trailerFields valid ne).2).trans (a.input.historyLength valid ne)
  have sp : u.regs.rsp = frame p := h.sp
  have mem : t.mem = s.mem.writeSize .q (slot p 72) count := by
    change s.mem.writeSize .q (u.regs.rsp+72) u.regs.rcx = _
    rw [sp,num];rfl
  have stack := scratch_frame e.geometry s.mem 72 (by decide) count
  have saved := h.saved.stackPut e.geometry 72 (by decide) count
  have read := scratch_written e.geometry s.mem 72 (by decide) count
  rw [← mem] at stack saved read
  have keep : View p (arena a t) (arena a s) :=
    keep_state stack e.geometry.stateValid fun _ st hit => e.geometry.stateApart _ st (stack_in hit)
  have prior (i : Nat) (fit : i+8 ≤ 120) (apart : 72+8 ≤ i ∨ i+8 ≤ 72) :
      t.mem.readSize .q (slot p i) = s.mem.readSize .q (slot p i) := by
    rw [mem];exact scratch_keep e.geometry _ 72 i (by decide) fit apart count
  refine ⟨t,?_,⟨⟨h.running,h.sp,h.fixed,saved,h.writes.trans (stack.weaken fun _ => Or.inr)⟩,
    rfl,h.base,h.index,h.connPtr,h.ptr,keep.trans h.view,(prior 16 (by decide) (by decide)).trans h.number⟩,
    h.delay,h.trailer,
    (prior 0 (by decide) (by decide)).trans h.seeds.cutoff,
    (prior 24 (by decide) (by decide)).trans h.seeds.latest,
    (prior 8 (by decide) (by decide)).trans h.seeds.cursor,
    (prior 80 (by decide) (by decide)).trans h.seeds.first,
    (prior 88 (by decide) (by decide)).trans h.seeds.last,
    (prior 96 (by decide) (by decide)).trans h.seeds.span,
    read⟩
  simpa only [trailerAtTrace,observe,h.trailer,sp] using path

end Quic.DetectLoss.Machine.X86_64
