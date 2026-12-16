import Proofs.QuicDetectLossSpaceLink
import Expected.QuicDetectLossX86SpaceRaw
import Proofs.QuicDetectLossX86SpaceStart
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

theorem initial_align (e : Loaded l a) :
    (buffers a).sp.toNat % 16 = os.profile.stack := by
  cases os <;> exact e.stackAligned

theorem SpaceStart.index (h : SpaceStart a s) (e : Loaded l a) :
    Space.X86_64.input s = space a := by
  unfold Space.X86_64.input
  rw [h.arg]
  rw [local_arg];exact h.indexWord

theorem SpaceStart.linked (h : SpaceStart a s) (e : Loaded l a) (z : SpaceEnv a d) :
    Space.Registered.LinkedCall os.profile (d.load .space) s.mem.read
      (fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i)) ((buffers a).output os.profile) := by
  have im : readsImage s.mem.read (buffers a).entry (fetchImage os.profile) := by
    let p := buffers a
    apply h.writes.image
    · have same : fetchImage os.profile = x86Image := by cases os <;> rfl
      rw [same]
      simpa only [buffers,e.caller] using e.wrapperImage
    intro i hi
    exact e.geometry.protect_code (address_inside _ e.geometry.codeValid hi)
  apply (bound_calls e d).space_linked e.geometry im
  cases os <;> exact z.window

theorem SpaceStart.child (h : SpaceStart a s) (z : SpaceEnv a d) :
    Space.X86_64.memoryImage (d.load .space).actualEntry s.mem =
      Space.Registered.image os.profile := by
  have len : (Space.Registered.image os.profile).length = 22 := by cases os <;> rfl
  apply List.ext_getElem
  · simp [Space.X86_64.memoryImage,len]
  intro i hi hj
  have lt : i < 22 := len ▸ hj
  simp only [Space.X86_64.memoryImage,List.getElem_map,List.getElem_range]
  have free : ¬ mutable os.profile (buffers a)
      ((d.load .space).actualEntry + BitVec.ofNat 64 i) :=
    by
      rintro (hit|hit)
      · exact z.state _ hit (address_inside _ z.valid lt)
      exact z.stack _ (stack_in hit) (address_inside _ z.valid lt)
  rw [h.writes _ free,z.child i hj]

end Quic.DetectLoss.Machine.X86_64
