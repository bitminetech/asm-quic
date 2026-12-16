import Proofs.QuicDetectLossReadSlot
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossRISCV64Visiting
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

def infoTrace (p : Buffers) (b : Address) := [event p 228 [(.read,b+16,8)]]

theorem info_run (e : Loaded l a)
    (valid : a.input.x.space ≤ 2) (store : Storage a.input) (h : Visiting a s i item 228) :
    ∃ t, Steps (buffers a).entry (infoTrace (buffers a) (slotPtr (buffers a) item)) s t ∧
      Visiting a t i item 232 ∧ HasWord t 5 (infoW a.input item) := by
  let p := buffers a
  have f : Field p (slotPtr p item+16) (item.offset+16) :=
    a.input.slotField valid h.atSlot 16 (by decide) (by decide)
  have same : View p (arena a s) (arena a s) := fun _ _ => rfl
  have stable := (Progress.stable (a := a.input) h.progress valid).slot_word valid store h.atSlot 16 (by decide)
  have val := (prior_word (s := s) same e f).trans stable
  let b := slotPtr p item
  have pc : At (a := a) l s 228 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have rd := one_load8 (src := 10) (dst := 5) e pc (by decide) (by decide) (by decide)
    b h.record 16 rfl (b+16) rfl ⟨by decide,f.aligned e.geometry,.inl (f.area e.geometry)⟩
  have read : mappedBytes (mapping a s) (b+16) 8 = infoW a.input item := val
  dsimp only at rd
  rw [read] at rd
  let t := regStep l.actualEntry 228 s 5 (infoW a.input item)
  have ct : At (a := a) l t 232 := rd.2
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
    regStep_keeps (h.record) (by decide) (by decide) (by decide)⟩,word_set (by decide) _⟩
  have x : s.regs.get? .x10 = some b := h.record
  unfold infoTrace event
  rw [buffer_entry e]
  simpa only [observe,reg,x,Option.getD_some,b,p] using rd.1

end Quic.DetectLoss.Machine.RISCV64
