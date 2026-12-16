import Proofs.QuicRefLostRISCV64Miss
import Proofs.QuicRefLostGeometry

noncomputable section
namespace Quic.RefLost.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



def livePtr (a : Invocation) := (buffers a).state + answer a

structure Live (a : Invocation) (s : RAMMachine) : Prop extends Control a s where
  refPtr : HasWord s 8 (frameRef a)
  stack : MemoryFrame ((buffers a).stackWrite .linuxRV).Contains (bytes a a.initial) (bytes a s)
  scratch : Scratch s
  ptr : HasWord s 10 (livePtr a)

theorem Live.view (h : Live a s) (e : Loaded l a) :
    View (buffers a) (arena a s) (arena a a.initial) :=
  h.stack.state e.geometry

def liveTrace (p : Buffers) : List Event :=
  [event p 186,event p 188]

theorem live_run (e : Loaded l a) (h : Selected a s)
    {mask : Address} (held : HasWord s 19 mask) (pc : AtSite a s 186) :
    ∃ t, Steps (buffers a).entry (liveTrace (buffers a)) s t ∧ Live a t ∧
      HasWord t 19 mask ∧ AtSite a t (if mask = 0 then 192 else 224) := by
  let p := buffers a
  have at186 : At (a := a) l s 186 := ⟨by rw [← buffer_entry e];exact pc,h.fixed⟩
  have add := one_add (lhs := 10) (rhs := 9) (dst := 10) e at186 (by decide)
    (by decide) (by decide) (by decide) _ _ h.result h.base rfl
  dsimp only at add
  rw [BitVec.add_comm (answer a)] at add
  let u := regStep l.actualEntry 186 s 10 (livePtr a)
  have ptr : HasWord u 10 (livePtr a) := word_set (by decide) _
  have sp : HasWord u 2 (frame p) := regStep_keeps h.sp (by decide) (by decide) (by decide)
  have rf : HasWord u 8 (frameRef a) := regStep_keeps h.refPtr (by decide) (by decide) (by decide)
  have bits : HasWord u 19 mask := regStep_keeps held (by decide) (by decide) (by decide)
  have br := one_branch (s := u) (off := 188) (lhs := 19) (rhs := 0) (target := 224) e add.2
    (by decide) .ne 36 mask 0 (by decide) (by decide) bits rfl rfl (pc_relative _ _ rfl) (by decide)
  dsimp only at br
  have cond : Quic.HeapFree.RISCV64.Condition.holds .ne mask 0 = decide (mask ≠ 0) := by
    simp [Quic.HeapFree.RISCV64.Condition.holds]
  rw [cond] at br
  by_cases eq : mask = 0
  · simp only [decide_eq_true_eq,ne_eq,eq,not_true_eq_false,not_false_eq_true,if_true,if_false] at br ⊢
    refine ⟨_,?_,⟨⟨skip_keeps sp (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,
      skip_keeps rf (by decide) (by decide),h.stack,h.scratch.regStep.skipStep,
      skip_keeps ptr (by decide) (by decide)⟩,
      skip_keeps (eq ▸ bits : HasWord u 19 0) (by decide) (by decide),?_⟩
    · unfold liveTrace event
      rw [buffer_entry e]
      exact add.1.append br.1
    · unfold AtSite
      rw [buffer_entry e]
      exact br.2.pc
  · simp only [decide_eq_true_eq,ne_eq,eq,not_true_eq_false,not_false_eq_true,if_true,if_false] at br ⊢
    refine ⟨_,?_,⟨⟨jump_keeps sp (by decide) (by decide),br.2.frame,h.saved,h.writes⟩,
      jump_keeps rf (by decide) (by decide),h.stack,h.scratch.regStep.jumpStep,
      jump_keeps ptr (by decide) (by decide)⟩,
      jump_keeps bits (by decide) (by decide),?_⟩
    · unfold liveTrace event
      rw [buffer_entry e]
      exact add.1.append br.1
    · unfold AtSite
      rw [buffer_entry e]
      exact br.2.pc

end Quic.RefLost.RISCV64
