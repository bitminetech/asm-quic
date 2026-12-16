import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86TrailerAt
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

structure HistoryWords (a : Invocation os) (s : Cpu) : Prop extends ClockState a s 286 where
  delay : s.regs.r13 = delayW a.input.x
  history : s.regs.rax = historyPtr (buffers a) a.input.ring
  cutoff : s.mem.readSize .q (slot (buffers a) 0) = cutoffW a.input.x
  latest : s.mem.readSize .q (slot (buffers a) 24) = 0
  cursor : s.mem.readSize .q (slot (buffers a) 8) = 0
  first : s.mem.readSize .q (slot (buffers a) 80) = 0
  last : s.mem.readSize .q (slot (buffers a) 88) = 0
  span : s.mem.readSize .q (slot (buffers a) 96) = 0
  remaining : s.mem.readSize .q (slot (buffers a) 72) = BitVec.ofNat 64 a.input.x.history.length

def historyWordsTrace (p : Buffers) (b : Address) : List Event :=
  [⟨addr p.entry 280,3,[(.read,b,8)]⟩,⟨addr p.entry 283,3,[]⟩]

theorem historyWords_run (e : Loaded l a) (targets : Targets (buffers a))
    (valid : a.input.x.space ≤ 2) (ne : a.input.x.occupied ≠ []) (h : Counted a s) :
    ∃ t, Steps (buffers a).entry (historyWordsTrace (buffers a) (trailerPtr (buffers a) a.input.ring)) s t ∧
      HistoryWords a t := by
  let p := buffers a
  have image := h.toControl.image e
  have code := canonical_code e
  let u : Cpu := {s with regs := {s.regs with rax := s.mem.readSize .q s.regs.rax},rip := addr p.entry 283}
  let t : Cpu := {u with regs := {u.regs with rax := u.regs.rax+u.regs.r15}, flags := Flags.add .q u.regs.rax u.regs.r15 u.flags,rip := addr p.entry 286}
  have path :=
    scalarStep (s := s) 280 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 280 ≠ 708) h))
      (scalarStep (s := u) 283 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 283 ≠ 708) h)) (.stop t))
  refine ⟨t,?_,⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,rfl,h.base,h.index,h.connPtr,h.ptr,h.view,h.number⟩,h.delay,?_,h.cutoff,h.latest,h.cursor,h.first,h.last,h.span,h.remaining⟩
  · simpa only [historyWordsTrace,observe,h.trailer] using path
  · change s.mem.readSize .q s.regs.rax + s.regs.r15 = _
    rw [h.trailer,h.base,BitVec.add_comm]
    exact congrArg ((buffers a).state + ·)
      ((prior_word h.view e (a.input.trailerFields valid ne).1).trans (a.input.historyBase valid ne))

end Quic.DetectLoss.Machine.X86_64
