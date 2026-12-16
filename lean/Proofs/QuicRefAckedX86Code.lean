import Expected.QuicRefAckedX86FindEnv
import Proofs.QuicRefAckedIsolation
import Proofs.QuicRefAckedX86Match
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

theorem FindStart.linked (h : FindStart a s) (e : Loaded l a) :
    RefStream.Registered.Linked os.profile (d.load .find) s.mem.read := by
  apply (bound_calls e d).find_linked e.geometry
  let p := buffers a
  apply h.writes.image
  · have same : image os.profile = x86Image := by cases os <;> rfl
    rw [same]
    simpa only [buffers,e.caller] using e.wrapperImage
  intro i hi
  exact e.geometry.protect_code (address_inside _ e.geometry.codeValid hi)

theorem FindStart.child (h : FindStart a s) (z : FindEnv a d) :
    RefStream.X86_64.memoryImage (d.load .find).actualEntry s.mem =
      RefStream.Registered.image os.profile := by
  have len : (RefStream.Registered.image os.profile).length = 63 := by cases os <;> rfl
  apply List.ext_getElem
  · simp [RefStream.X86_64.memoryImage,len]
  intro i hi hj
  have lt : i < 63 := len ▸ hj
  simp only [RefStream.X86_64.memoryImage,List.getElem_map,List.getElem_range]
  have free : ¬ ((buffers a).stackWrite os.profile).Contains
      ((d.load .find).actualEntry + BitVec.ofNat 64 i) :=
    fun hit => z.stack _ (stack_in hit) (address_inside _ z.valid lt)
  rw [h.stack _ free,z.child i hj]

end Quic.RefAcked.X86_64
