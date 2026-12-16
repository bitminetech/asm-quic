import Proofs.QuicDiscardSpaceRISCV64PN
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}


def spaceSetup (p : Buffers) : List Event := [event p 36,event p 40]

theorem space_start (e : Loaded l a) (h : Located a s) :
    ∃ t, Steps (buffers a).entry (spaceSetup (buffers a) ++ [callEvent (buffers a) .space]) s t ∧
      SpaceStart a t := by
  let p := buffers a
  have bound : (space a).toNat < 3 := valid_space (p := buffers a) (mem := (bytes a a.initial)) a.input
  have base : p.entry = l.actualEntry := buffer_entry e
  have pc : At (a := a) l s 36 := ⟨by rw [← base];exact h.pc,h.fixed⟩
  let u := regStep l.actualEntry 36 s 10 p.selector
  have arg := one_addi (src := 18) (dst := 10) e pc (by decide) (by decide) (by decide)
    p.request h.request 8 rfl
  have pc1 : At (a := a) l u 40 := arg.2
  let t := regStep l.actualEntry 40 u 11 (frame p + 112)
  have out := one_addi (src := 2) (dst := 11) e pc1 (by decide) (by decide) (by decide)
    (frame p) (regStep_keeps h.sp (by decide) (by decide) (by decide)) 112 rfl
  have c : Control a t := ⟨regStep_keeps (regStep_keeps h.sp (by decide) (by decide) (by decide))
    (by decide) (by decide) (by decide),out.2.frame,h.saved,h.writes⟩
  have pct : AtSite a t (callOffset .space) := by unfold AtSite;rw [buffer_entry e];exact out.2.pc
  obtain ⟨call,entered,view⟩ := launch_site e c .space pct h.scratch.regStep.regStep
  have run : Steps p.entry (spaceSetup p) s t := by
    unfold spaceSetup event
    rw [base]
    exact arg.1.append out.1
  have ptr : HasWord u 10 p.selector := word_set (by decide) _
  refine ⟨_,run.append call,entered,?_,?_,?_,?_,?_,bound,view.trans h.view⟩
  · exact launch_word p .space (regStep_keeps (regStep_keeps (h.base) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact launch_word p .space (regStep_keeps (regStep_keeps (h.request) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact launch_word p .space (regStep_keeps (regStep_keeps (h.connPtr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact launch_word p .space (regStep_keeps (ptr) (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact launch_word p .space (word_set (by decide) _) (by decide) (by decide) (by decide)

end Quic.DiscardSpace.Machine.RISCV64
