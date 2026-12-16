import Proofs.QuicRefAckedARM64Packet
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




structure OffsetReady (a : Invocation os) (s : State) : Prop extends Selected a s where
  pc : AtSite a s 88
  startValue : reg s 1 = (packet a).start

def offsetTrace (p : Buffers) (ref : Address) : List Event :=
  [⟨p.entry+80,4,[(.read,ref+8,8)]⟩,⟨p.entry+84,4,[]⟩]

theorem offset_run (e : Loaded l a) (h : Selected a s)
    (pc : AtSite a s 80) :
    ∃ t, Steps (buffers a).entry (offsetTrace (buffers a) (frameRef a)) s t ∧ OffsetReady a t := by
  let p := buffers a
  let u := scalar s 20
  let t := scalar u 21
  have loc : s.pc = p.entry + 80 := pc
  have grant : Grant s 20 := by
    change s.mem.canRead (reg s 20 + 8) 8 = true
    rw [h.refPtr]
    exact h.stack.readable _ _ (e.readable _ _ (.inl (ref_scope e 8 8 (by decide) (by decide))))
  have pos : u.pc = p.entry + 84 := by
    change s.pc + 4 = _
    rw [loc,BitVec.add_assoc];rfl
  have path := scalarStep (s := s) ⟨20,by decide⟩ (h.image e) h.running loc grant
    (scalarStep (s := u) ⟨21,by decide⟩ (h.image e) h.running pos trivial (.stop t))
  refine ⟨t,by simpa only [observe,offsetTrace,h.refPtr] using path,
    ⟨⟨h.running,h.sp,?_,h.saved,h.writes⟩,h.base,h.refPtr,h.stack,h.result,h.first⟩,?_,?_⟩
  · refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n29 n30
    have n1 : j ≠ 1#5 := by intro hj;subst j;exact (by decide : ¬ 18 ≤ (1#5).toNat) hi
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30]
    change ((s.regs.write 1 (s.mem.read64 (reg s 20 + 8))).write 1
      (reg u 1 &&& 0xffffffffffff)).read j = _
    simp [RegFile.read,RegFile.write,n1]
  · change u.pc+4 = p.entry + 88
    rw [pos,BitVec.add_assoc];rfl
  · change s.mem.read64 (reg s 20 + 8) &&& 0xffffffffffff = _
    rw [h.refPtr,h.start e,packed_start]

end Quic.RefAcked.ARM64
