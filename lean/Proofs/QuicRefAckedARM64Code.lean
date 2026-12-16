import Expected.QuicRefAckedARM64FindEnv
import Proofs.QuicRefAckedIsolation
import Proofs.QuicRefAckedARM64Match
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

theorem FindStart.linked (h : FindStart a s) (e : Loaded l a) (z : FindEnv a d):
    RefStream.Registered.Linked os.profile (d.load .find) s.mem.read8 := by
  apply (bound_calls e d).find_linked e.geometry
  let p := buffers a
  intro i hi
  rw [h.writes.outside _ (e.geometry.protect_code (address_inside _ e.geometry.codeValid hi))]
  exact z.wrapper i hi

theorem FindStart.child (h : FindStart a s) (z : FindEnv a d) :
    RefStream.ARM64.HasImage (d.load .find).actualEntry s.mem := by
  intro i
  obtain ⟨aligned,executable,fetched⟩ := z.child i
  refine ⟨aligned,(h.stack.executable _ _).trans executable,?_⟩
  rw [← fetched,h.stack.read32]
  intro j hj hit
  rw [BitVec.add_assoc,← BitVec.ofNat_add] at hit
  have bound : i.val < 21 := i.isLt
  exact z.stack _ (stack_in hit) (address_inside _ z.valid (by change 4*i.val+j < 84; omega))

end Quic.RefAcked.ARM64
