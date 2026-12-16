import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86EmptyRing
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

structure RingWords (a : Invocation os) (s : Cpu) : Prop extends Initialized a s 271 where
  trailer : s.regs.rax = trailerPtr (buffers a) a.input.ring

def ringWordsTrace (p : Buffers) (c : Address) : List Event :=
  [⟨addr p.entry 250,7,[(.read,c+2200,8)]⟩,⟨addr p.entry 257,4,[]⟩,
   ⟨addr p.entry 261,7,[(.read,c+2192,8)]⟩,⟨addr p.entry 268,3,[]⟩]

theorem ringWords_run (e : Loaded l a) (targets : Targets (buffers a))
    (valid : a.input.x.space ≤ 2) (ne : a.input.x.occupied ≠ []) (h : Initialized a s 250) :
    ∃ t, Steps (buffers a).entry (ringWordsTrace (buffers a) (connection a)) s t ∧ RingWords a t := by
  let p := buffers a
  let u : Cpu := {s with regs := {s.regs with rax := s.mem.readSize .q (s.regs.rbx+2200)},rip := addr p.entry 257}
  let v : Cpu := {shift7 u .rax .shl with rip := addr p.entry 261}
  let b := v.mem.readSize .q (v.regs.rbx+2192)
  let w : Cpu := {v with regs := {v.regs with rax := v.regs.rax+b}, flags := Flags.add .q v.regs.rax b v.flags, rip := addr p.entry 268}
  let t : Cpu := {w with regs := {w.regs with rax := w.regs.rax+w.regs.r15}, flags := Flags.add .q w.regs.rax w.regs.r15 w.flags, rip := addr p.entry 271}
  have image := h.toControl.image e
  have code := canonical_code e
  have path :=
    scalarStep (s := s) 250 (by decide) image h.pc h.running code
      targets.space targets.record targets.retire targets.congestion targets.persistent
      (fun h => False.elim ((by decide : 250 ≠ 708) h))
      (scalarStep (s := u) 257 (by decide) image rfl h.running code
        targets.space targets.record targets.retire targets.congestion targets.persistent
        (fun h => False.elim ((by decide : 257 ≠ 708) h))
        (scalarStep (s := v) 261 (by decide) image rfl h.running code
          targets.space targets.record targets.retire targets.congestion targets.persistent
          (fun h => False.elim ((by decide : 261 ≠ 708) h))
          (scalarStep (s := w) 268 (by decide) image rfl h.running code
            targets.space targets.record targets.retire targets.congestion targets.persistent
            (fun h => False.elim ((by decide : 268 ≠ 708) h)) (.stop t))))
  have f : Field p (connection a+2200) (a.input.c+2200) := a.input.connField 2200 (by decide) (by decide)
  have g : Field p (connection a+2192) (a.input.c+2192) := a.input.connField 2192 (by decide) (by decide)
  have ptr : v.regs.rbx = connection a := h.connPtr
  refine ⟨t,?_,⟨⟨⟨h.running,h.sp,h.fixed,h.saved,h.writes⟩,rfl,h.base,h.index,h.connPtr,h.ptr,h.view,h.number⟩,
    h.delay,h.seeds⟩,?_⟩
  · simpa only [ringWordsTrace,observe,h.connPtr,ptr] using path
  · change ((s.mem.readSize .q (s.regs.rbx+2200) <<< 7) +
      s.mem.readSize .q (s.regs.rbx+2192)) + s.regs.r15 = _
    rw [h.connPtr,(prior_word h.view e f).trans (a.input.ringCap valid ne),
        (prior_word h.view e g).trans (a.input.ringBase valid ne),h.base,
        BitVec.add_comm _ (buffers a).state,
      BitVec.add_comm _ (BitVec.ofNat 64 a.input.ring.base),trailer_offset]
    rfl

end Quic.DetectLoss.Machine.X86_64
