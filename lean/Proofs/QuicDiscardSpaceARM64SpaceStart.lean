import Proofs.QuicDiscardSpaceARM64PN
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
set_option maxHeartbeats 1900000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


def spaceSetup (p : Buffers) : List Event := [⟨p.entry+44,4,[]⟩,⟨p.entry+48,4,[]⟩]

theorem space_start (e : Loaded l a) (h : Located a s) :
    ∃ t, Steps (buffers a).entry (spaceSetup (buffers a) ++ [callEvent (buffers a) .space]) s t ∧
      SpaceStart a t := by
  let p := buffers a
  have bound : (space a).toNat < 3 := valid_space (p := buffers a) (mem := (bytes a.initial.mem)) a.input
  let u := scalar s 11
  let t := scalar u 12
  have pc1 : u.pc = p.entry + 48 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have pc2 : AtSite a t (callOffset .space) := by
    change u.pc+4 = p.entry + 52
    rw [pc1,BitVec.add_assoc];rfl
  have path := scalarStep (s := s) ⟨11,by decide⟩ (h.image e) h.running h.pc trivial
    (scalarStep (s := u) ⟨12,by decide⟩ (h.image e) h.running pc1 trivial (.stop t))
  have c : Control a t := by
    refine ⟨h.running,h.sp,⟨h.fixed.1,?_⟩,h.saved,h.writes⟩
    intro j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change ((s.regs.write 0 (reg s 20 + 8)).write 1 (s.sp+96)).read j = _
    have n0 : j ≠ 0#5 := by bv_omega
    have n1 : j ≠ 1#5 := by bv_omega
    simp [RegFile.read,RegFile.write,n0,n1]
  obtain ⟨call,entered,view⟩ := launch_site e c .space pc2
  refine ⟨_,path.append call,entered,h.base,h.request,h.connPtr,?_,?_,bound,view.trans h.view⟩
  · change reg s 20 + 8 = _
    rw [h.request];rfl
  · change s.sp + 96 = _
    rw [h.sp];cases os <;> rfl

end Quic.DiscardSpace.Machine.ARM64
