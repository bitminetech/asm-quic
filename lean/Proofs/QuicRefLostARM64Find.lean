import Proofs.QuicRefLostARM64Call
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




def findSetup (p : Buffers) : Event :=
  ⟨p.entry + 212,4,[]⟩

structure FindReady (a : Invocation os) (s : State) : Prop extends Gate a s where
  pc : AtSite a s (callOffset .find)
  out : reg s 2 = (buffers a).arg os.profile

theorem find_ready (e : Loaded l a) (h : Gate a s)
    {mask : Address} (bits : reg s 22 = mask) (pc : AtSite a s 212) :
    ∃ t, Steps (buffers a).entry [findSetup (buffers a)] s t ∧ FindReady a t ∧ reg t 22 = mask := by
  let p := buffers a
  let t := scalar s 53
  have loc : s.pc = p.entry + 212 := pc
  have step := scalarStep (s := s) ⟨53,by decide⟩ (h.image e) h.running loc trivial (.stop t)
  refine ⟨t,step,⟨⟨⟨h.running,h.sp,?_,h.saved,h.writes⟩,
    h.state,h.arg,h.base,h.refPtr,h.connPtr,h.stack⟩,?_,?_⟩,bits⟩
  · refine ⟨h.fixed.1,?_⟩
    intro j bound n19 n20 n21 n22 n23 n24 n29 n30
    have n2 : j ≠ 2#5 := by intro hj; subst j; contradiction
    rw [← h.fixed.2 j bound n19 n20 n21 n22 n23 n24 n29 n30]
    change (s.regs.write 2 (s.sp + 64)).read j = _
    simp [RegFile.read,RegFile.write,n2]
  · change s.pc + 4 = p.entry + 216
    rw [loc,BitVec.add_assoc]; rfl
  · change s.sp + 64 = _
    rw [h.sp]
    cases os <;> rfl

end Quic.RefLost.ARM64
