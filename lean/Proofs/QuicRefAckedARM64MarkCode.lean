import Expected.QuicRefAckedARM64MarkEnv
import Proofs.QuicRefAckedARM64Mark
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}




variable {d : Children l}
theorem MarkStart.child (h : MarkStart a s) (z : MarkEnv a d) :
    StreamResetAcked.ARM64.HasImage (d.load .reset).actualEntry s.mem := by
  intro i
  obtain ⟨aligned,executable,fetched⟩ := z.child i
  refine ⟨aligned,(h.stack.executable _ _).trans executable,?_⟩
  rw [← fetched,h.stack.read32]
  intro j hj hit
  rw [BitVec.add_assoc,← BitVec.ofNat_add] at hit
  have bound : i.val < 5 := i.isLt
  exact z.stack _ (stack_in hit) (address_inside _ z.valid (by change 4*i.val+j < 20; omega))



theorem mark_entry (l : Load os.profile) : (markLoad l).actualEntry = l.actualEntry := by
  cases os <;> rfl

theorem mark_link (l : Load os.profile) :
    (markLoad l).actualCall + 4 = continuation l := by
  cases os <;> rfl


theorem mark_site (d : Children l) :
    StreamResetAcked.Registered.LinkedCall (markOS os).profile (markLoad (d.load .reset)) 4 := by
  cases os <;> exact d.reset_linked

theorem mark_window (e : Loaded l a) (d : Children l) :
    (Region.mk (markLoad (d.load .reset)).actualCall 8).Valid := by
  have ext := (bound_calls e d).reset_extent
  cases os <;> exact ext

theorem MarkStart.apart (h : MarkStart a s) (e : Loaded l a) (d : Children l)
    (f : FlagSlot (buffers a) (answer a)) :
    (Region.mk (reg s 0) 8).Disjoint ⟨(markLoad (d.load .reset)).actualCall,8⟩ := by
  rw [h.flags]
  have apart := f.protected e.geometry (bound_calls e d)
  cases os <;> exact apart

end Quic.RefAcked.ARM64
