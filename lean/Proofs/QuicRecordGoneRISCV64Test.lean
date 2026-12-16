import Proofs.QuicRecordGoneRISCV64Init
import Proofs.QuicRecordGoneGeometry

noncomputable section
namespace Quic.RecordGone.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


def testTrace (p : Buffers) : List Event :=
  [event p 160]

theorem test_run (e : Loaded l a) {i : Nat}
    (h : Cursor a s i 160) (hi : i ≤ (frames a).length) :
    ∃ t, Steps (buffers a).entry (testTrace (buffers a)) s t ∧
      Cursor a t i (if i = (frames a).length then 206 else 164) ∧
      View (buffers a) (arena a t) (arena a s) := by
  let p := buffers a
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 160 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  have br := one_branch (lhs := 22) (rhs := 0) (target := 206) e pc (by decide)
    .eq 46 (left a i) 0 (by decide) (by decide) h.remaining rfl rfl (pc_relative _ _ rfl) (by decide)
  have test : Quic.HeapFree.RISCV64.Condition.eq.holds (left a i) 0 =
      decide (i = (frames a).length) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq]
    exact left_end a hi
  dsimp only at br
  simp only [test,decide_eq_true_eq] at br
  by_cases q : i = (frames a).length
  · rw [if_pos q,if_pos q] at br
    rw [if_pos q]
    refine ⟨_,?_,⟨⟨jump_keeps h.sp (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,
      by unfold AtSite;rw [buffer_entry e];exact br.2.pc,
      jump_keeps h.base (by decide) (by decide),jump_keeps h.recPtr (by decide) (by decide),
      jump_keeps h.connPtr (by decide) (by decide),jump_keeps h.ack (by decide) (by decide),h.scratch.jumpStep,
      jump_keeps h.cursor (by decide) (by decide),jump_keeps h.remaining (by decide) (by decide)⟩,fun _ _ => rfl⟩
    unfold testTrace event
    rw [buffer_entry e];exact br.1
  · rw [if_neg q,if_neg q] at br
    rw [if_neg q]
    refine ⟨_,?_,⟨⟨skip_keeps h.sp (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,
      by unfold AtSite;rw [buffer_entry e];exact br.2.pc,
      skip_keeps h.base (by decide) (by decide),skip_keeps h.recPtr (by decide) (by decide),
      skip_keeps h.connPtr (by decide) (by decide),skip_keeps h.ack (by decide) (by decide),h.scratch.skipStep,
      skip_keeps h.cursor (by decide) (by decide),skip_keeps h.remaining (by decide) (by decide)⟩,fun _ _ => rfl⟩
    unfold testTrace event
    rw [buffer_entry e];exact br.1

end Quic.RecordGone.RISCV64