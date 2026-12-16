import Proofs.QuicRefLostARM64Packet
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




structure OffsetReady (a : Invocation os) (s : State) : Prop extends Live a s where
  pc : AtSite a s 244
  startValue : reg s 9 = (packet a).first

def offsetTrace (p : Buffers) (ref : Address) : List Event :=
  [⟨p.entry+236,4,[(.read,ref+8,8)]⟩,⟨p.entry+240,4,[]⟩]

theorem offset_run (e : Loaded l a) (h : Live a s)
    (pc : AtSite a s 236) :
    ∃ t, Steps (buffers a).entry (offsetTrace (buffers a) (frameRef a)) s t ∧ OffsetReady a t := by
  let p := buffers a
  let u := scalar s 59
  let t := scalar u 60
  have loc : s.pc = p.entry + 236 := pc
  have grant : Grant s 59 := by
    change s.mem.canRead (reg s 20 + 8) 8 = true
    rw [h.refPtr]
    exact h.stack.readable _ _ (e.readable _ _ (.inl (ref_scope e 8 8 (by decide) (by decide))))
  have pos : u.pc = p.entry + 240 := by
    change s.pc + 4 = _
    rw [loc,BitVec.add_assoc];rfl
  have path := scalarStep (s := s) ⟨59,by decide⟩ (h.image e) h.running loc grant
    (scalarStep (s := u) ⟨60,by decide⟩ (h.image e) h.running pos trivial (.stop t))
  refine ⟨t,by simpa only [observe,offsetTrace,h.refPtr] using path,
    ⟨⟨h.running,h.sp,?_,h.saved,h.writes⟩,h.refPtr,h.stack,h.ptr⟩,?_,?_⟩
  · refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n29 n30
    have n9 : j ≠ 9#5 := by intro hj;subst j;exact (by decide : ¬ 18 ≤ (9#5).toNat) hi
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30]
    change ((s.regs.write 9 (s.mem.read64 (reg s 20 + 8))).write 9
      (reg u 9 &&& 0xffffffffffff)).read j = _
    simp [RegFile.read,RegFile.write,n9]
  · change u.pc+4 = p.entry + 244
    rw [pos,BitVec.add_assoc];rfl
  · change s.mem.read64 (reg s 20 + 8) &&& 0xffffffffffff = _
    rw [h.refPtr,h.start e,packed_start]

end Quic.RefLost.ARM64
