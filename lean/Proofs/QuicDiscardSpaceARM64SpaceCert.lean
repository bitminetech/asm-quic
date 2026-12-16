import Proofs.QuicDiscardSpaceARM64SpaceCode
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

variable {d : Children l}

theorem child_sp (p : Buffers) (os : OS) :
    p.childSP os.profile = frame p := by cases os <;> exact BitVec.sub_zero _

theorem space_entry (l : Load os.profile) : (spaceLoad l).actualEntry = l.actualEntry := by
  cases os <;> rfl

theorem space_link (l : Load os.profile) :
    (spaceLoad l).actualCall + 4 = continuation l := by
  cases os <;> rfl

theorem SpaceStart.site (h : SpaceStart a s) (e : Loaded l a) (z : SpaceEnv a d) :
    Space.Registered.LinkedCall (spaceOS os).profile (spaceLoad (d.load .space)) s.mem.read8
      (fun v n => s.mem.canExec v n = true) (Space.ARM64.outputPtr s) := by
  rw [show Space.ARM64.outputPtr s = _ from h.out]
  have link := h.linked e z
  cases os <;> exact link

theorem SpaceStart.arg_align (h : SpaceStart a s) (e : Loaded l a) :
    (Space.ARM64.outputPtr s).toNat % 8 = 0 := by
  rw [show Space.ARM64.outputPtr s = _ from h.out]
  exact e.geometry.arg_align (initial_align e)

theorem SpaceStart.stack_align (h : SpaceStart a s) (e : Loaded l a) :
    s.sp.toNat % 16 = 0 := by
  have align := e.geometry.child_align (initial_align e)
  rw [child_sp,show os.profile.stack = 0 by cases os <;> rfl] at align
  rw [h.sp]
  exact align

theorem SpaceStart.outCode (h : SpaceStart a s) (e : Loaded l a) (z : SpaceEnv a d) :
    ∀ i j, i < 28 → j < 8 →
      (spaceLoad (d.load .space)).actualEntry + BitVec.ofNat 64 i ≠
        Space.ARM64.outputPtr s + BitVec.ofNat 64 j := by
  intro i j hi hj
  rw [space_entry,show Space.ARM64.outputPtr s = _ from h.out]
  intro eq
  have hit := address_inside _ z.valid hi
  rw [eq] at hit
  exact e.geometry.output_separate z.stack _ (e.geometry.output_byte hj) hit

end Quic.DiscardSpace.Machine.ARM64
