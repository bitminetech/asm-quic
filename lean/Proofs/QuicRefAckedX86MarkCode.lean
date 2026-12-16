import Expected.QuicRefAckedX86MarkEnv
import Proofs.QuicRefAckedX86Mark
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l}
theorem MarkStart.child (h : MarkStart a s) (z : MarkEnv a d) :
    StreamResetAcked.X86_64.memoryImage (d.load .reset).actualEntry s.mem =
      StreamResetAcked.X86_64.byteImage := by
  have len : (StreamResetAcked.X86_64.byteImage).length = 7 := by rfl
  apply List.ext_getElem
  · simp [StreamResetAcked.X86_64.memoryImage,len]
  intro i hi hj
  have lt : i < 7 := len ▸ hj
  simp only [StreamResetAcked.X86_64.memoryImage,List.getElem_map,List.getElem_range]
  have free : ¬ ((buffers a).stackWrite os.profile).Contains
      ((d.load .reset).actualEntry + BitVec.ofNat 64 i) :=
    fun hit => z.stack _ (stack_in hit) (address_inside _ z.valid lt)
  rw [h.stack _ free,z.child i hj]



theorem mark_entry (l : Load os.profile) : (markLoad l).actualEntry = l.actualEntry := by
  cases os <;> rfl

theorem mark_link (l : Load os.profile) :
    (markLoad l).actualCall + 5 = continuation l := by
  cases os <;> rfl


theorem mark_site (d : Children l) :
    StreamResetAcked.Registered.LinkedCall (markOS os).profile (markLoad (d.load .reset)) 2 := by
  cases os <;> exact d.reset_linked

theorem mark_window (e : Loaded l a) (d : Children l) :
    (Region.mk (markLoad (d.load .reset)).actualCall 7).Valid := by
  have ext := (bound_calls e d).reset_extent
  cases os <;> exact ext

theorem MarkStart.apart (h : MarkStart a s) (e : Loaded l a) (d : Children l)
    (f : FlagSlot (buffers a) (answer a)) :
    (Region.mk (s.regs.rdi) 8).Disjoint ⟨(markLoad (d.load .reset)).actualCall,7⟩ := by
  rw [h.flags]
  have apart := f.protected e.geometry (bound_calls e d)
  cases os <;> exact apart

end Quic.RefAcked.X86_64
