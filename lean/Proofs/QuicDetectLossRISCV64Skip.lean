import Proofs.QuicDetectLossRISCV64SizeTest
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
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


def skipCCTrace (p : Buffers) : List Event := [event p 448]

theorem skipCC (e : Loaded l a) (h : Control a s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 448)) (zero : HasWord s 24 0) :
    ∃ t, Steps (buffers a).entry (skipCCTrace (buffers a)) s t ∧
      Control a t ∧ t.regs.get? .PC = some (address (buffers a).entry 466) ∧ bytes a t = bytes a s := by
  let p := buffers a
  have atSite : At (a := a) l s 448 := ⟨by rw [← buffer_entry e];exact pc,h.fixed⟩
  have br := one_branch (lhs := 24) (rhs := 0) (target := 466) e atSite (by decide)
    .eq 18 0 0 (by decide) (by decide) zero rfl rfl (pc_relative _ _ rfl) (by decide)
  dsimp only [Quic.HeapFree.RISCV64.Condition.holds] at br
  refine ⟨_,?_,⟨jump_keeps h.sp (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,
    by rw [buffer_entry e];exact br.2.pc,rfl⟩
  unfold skipCCTrace event
  rw [buffer_entry e]
  exact br.1

def skipPCTrace (p : Buffers) : List Event := [event p 466 [(.read,frame p+176,8)],event p 468]

theorem skipPC (e : Loaded l a) (h : Control a s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 466)) (zero : getLocal (buffers a) (bytes a s) 48 = 0) :
    ∃ t, Steps (buffers a).entry (skipPCTrace (buffers a)) s t ∧
      Control a t ∧ t.regs.get? .PC = some (address (buffers a).entry 480) ∧ bytes a t = bytes a s := by
  let p := buffers a
  have atSite : At (a := a) l s 466 := ⟨by rw [← buffer_entry e];exact pc,h.fixed⟩
  have scope := (stackScope e 176 (by decide) (by decide)).1
  have rd := one_load8 (src := 2) (dst := 5) e atSite (by decide) (by decide) (by decide)
    (frame p) h.sp 176 rfl (slot p 176) rfl scope
  have z : mappedBytes (mapping a s) (slot p 176) 8 = 0 :=
    (mappedWord (stackFit e.geometry (d := 176) (by decide)).2.2
      (show bytes a s = bytes a s from rfl)).trans zero
  dsimp only at rd
  rw [z] at rd
  let u := regStep l.actualEntry 466 s 5 0
  have cu : At (a := a) l u 468 := rd.2
  have sp : HasWord u 2 (frame p) := regStep_keeps h.sp (by decide) (by decide) (by decide)
  have br := one_branch (lhs := 5) (rhs := 0) (target := 480) e cu (by decide)
    .eq 12 0 0 (by decide) (by decide) (word_set (by decide) _) rfl rfl (pc_relative _ _ rfl) (by decide)
  dsimp only [Quic.HeapFree.RISCV64.Condition.holds] at br
  refine ⟨_,?_,⟨jump_keeps sp (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,
    by rw [buffer_entry e];exact br.2.pc,rfl⟩
  unfold skipPCTrace event
  rw [buffer_entry e]
  have x : s.regs.get? .x2 = some (frame p) := h.sp
  simpa only [observe,reg,x,Option.getD_some,List.cons_append,List.nil_append] using rd.1.append br.1

end Quic.DetectLoss.Machine.RISCV64
