import Proofs.QuicRefLostX86SpaceStart
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l}


theorem SpaceStart.index (h : SpaceStart a s) (e : Loaded l a) :
    Space.X86_64.input s = (req a).space := by
  unfold Space.X86_64.input
  rw [h.arg]
  exact input_read e.geometry h.stack 16 (by decide)

theorem SpaceStart.linked (h : SpaceStart a s) (e : Loaded l a) (z : SpaceEnv a d) :
    Space.Registered.LinkedCall os.profile (d.load .space) s.mem.read
      (fun v n => ∀ i < n, a.executable (v + BitVec.ofNat 64 i)) ((buffers a).arg os.profile) := by
  have im : readsImage s.mem.read (buffers a).entry (image os.profile) := by
    let p := buffers a
    apply h.writes.image
    · have same : image os.profile = x86Image := by cases os <;> rfl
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
  have free : ¬ ((buffers a).stackWrite os.profile).Contains
      ((d.load .space).actualEntry + BitVec.ofNat 64 i) :=
    fun hit => z.stack _ (stack_in hit) (address_inside _ z.valid lt)
  rw [h.stack _ free,z.child i hj]

end Quic.RefLost.X86_64
