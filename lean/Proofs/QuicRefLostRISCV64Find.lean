import Proofs.QuicRefLostRISCV64Call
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




def findSetup (p : Buffers) : Event :=
  event p 176

structure FindReady (a : Invocation) (s : RAMMachine) : Prop extends Gate a s where
  pc : AtSite a s (callOffset .find)
  out : HasWord s 12 ((buffers a).arg .linuxRV)

theorem find_ready (e : Loaded l a) (h : Gate a s)
    {mask : Address} (bits : HasWord s 19 mask) (pc : AtSite a s 176) :
    ∃ t, Steps (buffers a).entry [findSetup (buffers a)] s t ∧ FindReady a t ∧ HasWord t 19 mask := by
  let p := buffers a
  have at176 : At (a := a) l s 176 := ⟨by rw [← buffer_entry e]; exact pc,h.fixed⟩
  have step := one_addi (src := 2) (dst := 12) e at176 (by decide) (by decide) (by decide)
    (frame p) h.sp 80 rfl
  rw [buffer_entry e]
  refine ⟨_,?_,⟨⟨⟨regStep_keeps h.sp (by decide) (by decide) (by decide),step.2.frame,h.saved,h.writes⟩,
    regStep_keeps h.state (by decide) (by decide) (by decide),
    regStep_keeps h.arg (by decide) (by decide) (by decide),
    regStep_keeps h.base (by decide) (by decide) (by decide),
    regStep_keeps h.refPtr (by decide) (by decide) (by decide),h.scratch.regStep,
    regStep_keeps h.connPtr (by decide) (by decide) (by decide),h.stack⟩,
    ?_,word_set (by decide) _⟩,regStep_keeps bits (by decide) (by decide) (by decide)⟩
  · unfold findSetup event
    rw [buffer_entry e]
    exact step.1
  · unfold AtSite
    rw [buffer_entry e]
    exact step.2.pc

end Quic.RefLost.RISCV64
