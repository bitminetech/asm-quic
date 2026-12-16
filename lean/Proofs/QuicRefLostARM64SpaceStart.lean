import Proofs.QuicRefLostSpaceLink
import Expected.QuicRefLostARM64SpaceRaw
import Proofs.QuicRefLostARM64Retry
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}




def spaceSetup (p : Buffers) : List Event :=
  [⟨p.entry+60,4,[]⟩,⟨p.entry+64,4,[]⟩]

structure SpaceStart (a : Invocation os) (s : State) : Prop extends Launched a .space s where
  arg : reg s 0 = (buffers a).request + 16
  connPtr : reg s 21 = connection a
  refPtr : reg s 20 = frameRef a
  stack : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem
  out : reg s 1 = (buffers a).arg os.profile

theorem space_start (e : Loaded l a) (h : Testing a s 60) :
    ∃ t, Steps (buffers a).entry (spaceSetup (buffers a) ++ [callEvent (buffers a) .space]) s t ∧
      SpaceStart a t := by
  let p := buffers a
  let u := scalar s 15
  let t := scalar u 16
  have pc1 : s.pc = p.entry + 60 := h.pc
  have pc2 : u.pc = p.entry + 64 := by
    change s.pc + 4 = _
    rw [pc1,BitVec.add_assoc];rfl
  have run := scalarStep (s := s) ⟨15,by decide⟩ (h.image e) h.running pc1 trivial
    (scalarStep (s := u) ⟨16,by decide⟩ (h.image e) h.running pc2 trivial (.stop t))
  have c : Control a t := by
    refine ⟨h.running,h.sp,⟨h.fixed.1,?_⟩,h.saved,h.writes⟩
    intro j hi n19 n20 n21 n22 n23 n24 n29 n30
    have n0 : j ≠ 0#5 := by intro hj; subst j;contradiction
    have n1 : j ≠ 1#5 := by intro hj; subst j;contradiction
    rw [← h.fixed.2 _ hi n19 n20 n21 n22 n23 n24 n29 n30]
    change ((s.regs.write 0 (reg s 1 + 16)).write 1 (s.sp + 64)).read j = _
    simp [RegFile.read,RegFile.write,n0,n1]
  have pc : AtSite a t (callOffset .space) := by
    change u.pc + 4 = p.entry + 68
    rw [pc2,BitVec.add_assoc];rfl
  obtain ⟨call,entered,_⟩ := launch_site e c .space pc
  refine ⟨_,run.append call,entered,?_,h.connPtr,h.refPtr,h.stack,?_⟩
  · change reg s 1 + 16 = _
    rw [h.arg]
  · change s.sp + 64 = _
    rw [h.sp];cases os <;> rfl

end Quic.RefLost.ARM64
