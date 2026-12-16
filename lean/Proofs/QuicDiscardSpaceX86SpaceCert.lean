import Proofs.QuicDiscardSpaceX86SpaceCode
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)

variable {d : Children l}

theorem space_entry (l : Load os.profile) : (spaceLoad l).actualEntry = l.actualEntry := by
  cases os <;> rfl

theorem space_link (l : Load os.profile) :
    (spaceLoad l).actualCall + 5 = continuation l := by
  cases os <;> rfl

theorem SpaceStart.site (h : SpaceStart a s) (e : Loaded l a) (z : SpaceEnv a d) :
    Space.Registered.LinkedCall (spaceOS os).profile (spaceLoad (d.load .space)) s.mem.read
      (fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i)) s.regs.rsi := by
  rw [h.out]
  have link := h.linked e z
  cases os <;> exact link

theorem SpaceStart.arg_align (h : SpaceStart a s) (e : Loaded l a) :
    s.regs.rsi.toNat % 8 = 0 := by
  rw [h.out]
  exact e.geometry.arg_align (initial_align e)

theorem SpaceStart.stack_align (h : SpaceStart a s) (e : Loaded l a) :
    s.regs.rsp.toNat % 16 = 8 := by
  have align := e.geometry.child_align (initial_align e)
  rw [child_sp,show os.profile.stack = 8 by cases os <;> rfl] at align
  rw [h.sp]
  exact align

theorem SpaceStart.outCode (h : SpaceStart a s) (e : Loaded l a) (z : SpaceEnv a d) :
    ∀ i j, i < 22 → j < 8 →
      (spaceLoad (d.load .space)).actualEntry + BitVec.ofNat 64 i ≠
        s.regs.rsi + BitVec.ofNat 64 j := by
  intro i j hi hj
  rw [space_entry,h.out]
  intro eq
  have hit := address_inside _ z.valid hi
  rw [eq] at hit
  exact e.geometry.output_separate z.stack _ (e.geometry.output_byte hj) hit

end Quic.DiscardSpace.Machine.X86_64
