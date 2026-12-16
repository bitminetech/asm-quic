import Proofs.QuicRefLostSpaceLink
import Expected.QuicRefLostRISCV64SpaceRaw
import Proofs.QuicRefLostRISCV64Retry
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




def spaceSetup (p : Buffers) : List Event :=
  [event p 52,event p 56]

structure SpaceStart (a : Invocation) (s : RAMMachine) : Prop extends Launched a .space s where
  arg : HasWord s 10 ((buffers a).request + 16)
  connPtr : HasWord s 18 (connection a)
  refPtr : HasWord s 8 (frameRef a)
  stack : MemoryFrame ((buffers a).stackWrite .linuxRV).Contains (bytes a a.initial) (bytes a s)
  out : HasWord s 11 ((buffers a).arg .linuxRV)

theorem space_start (e : Loaded l a) (h : Testing a s 52) :
    ∃ t, Steps (buffers a).entry (spaceSetup (buffers a) ++ [callEvent (buffers a) .space]) s t ∧
      SpaceStart a t := by
  let p := buffers a
  have begin_ : At (a := a) l s 52 := ⟨by rw [← buffer_entry e];exact h.pc,h.fixed⟩
  have x := one_addi (src := 11) (dst := 10) e begin_ (by decide) (by decide) (by decide)
    p.request h.arg 16 rfl
  let u := regStep l.actualEntry 52 s 10 (p.request + 16)
  have sp : HasWord u 2 (frame p) := regStep_keeps h.sp (by decide) (by decide) (by decide)
  have y := one_addi (src := 2) (dst := 11) e (show At (a := a) l u 56 from x.2)
    (by decide) (by decide) (by decide) (frame p) sp 80 rfl
  let t := regStep l.actualEntry 56 u 11 (frame p + 80)
  have c : Control a t := ⟨regStep_keeps sp (by decide) (by decide) (by decide),y.2.frame,h.saved,h.writes⟩
  have pc : AtSite a t (callOffset .space) := by unfold AtSite;rw [buffer_entry e];exact y.2.pc
  obtain ⟨call,entered,_⟩ := launch_site e c .space pc h.scratch.regStep.regStep
  have run : Steps (buffers a).entry (spaceSetup (buffers a)) s t := by
    unfold spaceSetup event
    rw [buffer_entry e]
    exact x.1.append y.1
  refine ⟨_,run.append call,entered,?_,?_,?_,h.stack,?_⟩
  · have ptr : HasWord u 10 (p.request+16) := word_set (by decide) _
    exact launch_word _ _ (regStep_keeps ptr (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact launch_word _ _ (regStep_keeps (regStep_keeps h.connPtr (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact launch_word _ _ (regStep_keeps (regStep_keeps h.refPtr (by decide) (by decide) (by decide))
      (by decide) (by decide) (by decide)) (by decide) (by decide) (by decide)
  · exact launch_word _ _ (word_set (by decide) _) (by decide) (by decide) (by decide)

end Quic.RefLost.RISCV64
