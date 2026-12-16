import Proofs.QuicDetectLossX86SpaceCert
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
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)

variable {d : Children l}

theorem SpaceStart.admit (h : SpaceStart a s) (e : Loaded l a) (z : SpaceEnv a d) :
    Nonempty (Space.X86_64.Entry (spaceOS os) (spaceLoad (d.load .space)) s) := by
  let p := buffers a
  have g := e.geometry
  have bound := bound_calls e d
  have sp : s.regs.rsp = p.childSP os.profile := by rw [child_sp]; exact h.sp
  have bytes : os.profile.stack = 8 := by cases os <;> rfl
  have stack := g.child_valid
  rw [bytes] at stack
  refine ⟨⟨a.readable,a.writable,a.executable,h.running,?_,?_,?_,?_,?_,?_,
    h.arg_align e,h.stack_align e,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,h.outCode e z,h.site e z⟩⟩
  · rw [space_entry,show (spaceOS os).profile = os.profile by cases os <;> rfl]
    exact h.child z
  · rw [space_entry,destination bound];exact h.pc
  · rw [h.index e];exact h.valid
  · rw [space_link,continuation_eq bound];exact h.link
  · rw [h.link];exact canonical_code e 60 (by decide)
  · rw [h.arg];exact g.arg_align (initial_align e)
  · exact (congrArg Prod.fst h.fixed).trans e.directionClear
  · rw [h.arg];exact g.arg_valid
  · rw [h.out];exact g.output_valid
  · rw [sp];exact stack
  · rw [space_entry];exact z.valid
  · rw [h.arg]
    exact fun _ hi => (e.readable _ (.inr (.inr (stack_in (offset_in g.write_valid g.arg_word hi))))).1
  · rw [h.out]
    exact fun _ hi => (e.writable _ (.inr (g.in_stack (g.output_byte hi)))).1
  · rw [sp]
    have area := g.child_area
    rw [bytes] at area
    exact fun _ hi => (e.readable _ (.inr (.inr (stack_in (offset_in g.write_valid area hi))))).1
  · rw [space_entry]
    exact fun _ hi => (z.executable _ (address_inside _ z.valid hi)).1
  · rw [h.out,h.arg];exact g.distinct
  · rw [sp,h.out]
    intro i j hi hj eq
    have hit := address_inside _ stack hi
    rw [eq] at hit
    have dis := g.output_child
    rw [bytes] at dis
    exact dis _ (g.output_byte hj) hit

end Quic.DetectLoss.Machine.X86_64
