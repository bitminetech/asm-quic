import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64SpaceTest
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


variable {i off : Nat} {item : Expected.Slot}

def readTimeTrace (p : Buffers) (b : Address) : List Event := [event p 264 [(.read,b+8,8)]]

theorem readTime_run (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (store : Storage a.input) (h : Visiting a s i item 264)
    (info : HasWord s 5 (infoW a.input item)) (pn : HasWord s 6 (packetNumberW a.input item)) :
    ∃ t, Steps (buffers a).entry (readTimeTrace (buffers a) (slotPtr (buffers a) item)) s t ∧
      Visiting a t i item 268 ∧ HasWord t 5 (infoW a.input item) ∧ HasWord t 6 (packetNumberW a.input item) ∧ HasWord t 7 (packetTimeW a.input item) := by
  let p := buffers a
  have f : Field p (slotPtr p item+8) (item.offset+8) := by
    exact a.input.slotField valid h.atSlot 8 (by decide) (by decide)
  have same : View p (arena a s) (arena a s) := fun _ _ => rfl
  have stable := (Progress.stable (a := a.input) h.progress valid).slot_word valid store h.atSlot 8 (by decide)
  have val := (prior_word (s := s) same e f).trans stable
  let b := slotPtr p item
  have pc : At (a := a) l s 264 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have rd := one_load8 (src := 10) (dst := 7) e pc (by decide) (by decide) (by decide)
    b h.record 8 rfl (b+8) rfl ⟨by decide,f.aligned e.geometry,.inl (f.area e.geometry)⟩
  have read : mappedBytes (mapping a s) (b+8) 8 = packetTimeW a.input item := val
  dsimp only at rd
  rw [read] at rd
  let t := regStep l.actualEntry 264 s 7 (packetTimeW a.input item)
  have ct : At (a := a) l t 268 := rd.2
  refine ⟨t,?_,⟨⟨regStep_keeps (h.sp) (by decide) (by decide) (by decide),ct.frame,h.saved,h.writes⟩,by rw [buffer_entry e];exact ct.pc,h.atSlot,h.progress,
    regStep_keeps (h.base) (by decide) (by decide) (by decide),
    regStep_keeps (h.index) (by decide) (by decide) (by decide),
    regStep_keeps (h.connPtr) (by decide) (by decide) (by decide),
    h.scratch.regStep,
    regStep_keeps (h.ptr) (by decide) (by decide) (by decide),
    regStep_keeps (h.number) (by decide) (by decide) (by decide),
    regStep_keeps (h.delay) (by decide) (by decide) (by decide),
    regStep_keeps (h.cutoff) (by decide) (by decide) (by decide),
    regStep_keeps (h.latest) (by decide) (by decide) (by decide),
    regStep_keeps (h.cursor) (by decide) (by decide) (by decide),
    h.first,
    h.last,
    h.span,
    h.history,
    h.remaining,
    regStep_keeps (h.record) (by decide) (by decide) (by decide)⟩,
    regStep_keeps (info) (by decide) (by decide) (by decide),
      regStep_keeps (pn) (by decide) (by decide) (by decide),word_set (by decide) _⟩
  have x : s.regs.get? .x10 = some b := h.record
  unfold readTimeTrace event
  rw [buffer_entry e]
  simpa only [observe,reg,x,Option.getD_some,b,p,BitVec.add_zero] using rd.1

end Quic.DetectLoss.Machine.RISCV64
