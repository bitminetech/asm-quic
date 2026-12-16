import Proofs.QuicRefLostARM64Offset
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




structure Params (a : Invocation os) (s : State) : Prop extends Live a s where
  pc : AtSite a s 260
  startValue : reg s 9 = (packet a).first
  stopValue : reg s 10 = (packet a).stop
  finValue : reg s 11 = (packet a).fin

def paramTrace (p : Buffers) (ref : Address) : List Event :=
  [⟨p.entry+244,4,[(.read,ref+14,2)]⟩,⟨p.entry+248,4,[]⟩,⟨p.entry+252,4,[(.read,ref+1,1)]⟩,⟨p.entry+256,4,[]⟩]

theorem param_run (e : Loaded l a) (h : OffsetReady a s) :
    ∃ t, Steps (buffers a).entry (paramTrace (buffers a) (frameRef a)) s t ∧ Params a t := by
  let p := buffers a
  let u := scalar s 61
  let w := scalar u 62
  let v := scalar w 63
  let t := scalar v 64
  have loc : s.pc = p.entry + 244 := h.pc
  have pc1 : u.pc = p.entry + 248 := by
    change s.pc + 4 = _
    rw [loc,BitVec.add_assoc];rfl
  have pcw : w.pc = p.entry + 252 := by
    change u.pc + 4 = _
    rw [pc1,BitVec.add_assoc];rfl
  have pc2 : v.pc = p.entry + 256 := by
    change w.pc + 4 = _
    rw [pcw,BitVec.add_assoc];rfl
  have gr : Grant s 61 := by
    change s.mem.canRead (reg s 20 + 14) 2 = true
    rw [h.refPtr]
    exact h.stack.readable _ _ (e.readable _ _ (.inl (ref_scope e 14 2 (by decide) (by decide))))
  have gf : Grant w 63 := by
    change s.mem.canRead (reg s 20 + 1) 1 = true
    rw [h.refPtr]
    exact h.stack.readable _ _ (e.readable _ _ (.inl (ref_scope e 1 1 (by decide) (by decide))))
  have image := h.image e
  have path := scalarStep (s := s) ⟨61,by decide⟩ image h.running loc gr
    (scalarStep (s := u) ⟨62,by decide⟩ image h.running pc1 trivial
      (scalarStep (s := w) ⟨63,by decide⟩ image h.running pcw gf
      (scalarStep (s := v) ⟨64,by decide⟩ image h.running pc2 trivial (.stop t))))
  have ptr : reg w 20 = frameRef a := h.refPtr
  refine ⟨t,by simpa only [paramTrace,observe,ptr,h.refPtr] using path,
    ⟨⟨h.running,h.sp,?_,h.saved,h.writes⟩,h.refPtr,h.stack,h.ptr⟩,
    ?_,h.startValue,?_,?_⟩
  · refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n29 n30
    have n2 : j ≠ 10#5 := by intro hj;subst j;exact (by decide : ¬ 18 ≤ (10#5).toNat) hi
    have n3 : j ≠ 11#5 := by intro hj;subst j;exact (by decide : ¬ 18 ≤ (11#5).toNat) hi
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30]
    change ((((s.regs.write 10 ((s.mem.read16 (reg s 20+14)).setWidth 64)).write 10 (reg u 9 + reg u 10)).write 11
      ((w.mem.read8 (reg w 20+1)).setWidth 64)).write 11 (reg v 11 &&& 1)).read j = _
    simp [RegFile.read,RegFile.write,n2,n3]
  · change v.pc + 4 = p.entry + 260
    rw [pc2,BitVec.add_assoc];rfl
  · change reg s 9 + (s.mem.read16 (reg s 20 + 14)).setWidth 64 = _
    rw [h.refPtr,h.toLive.length e,h.startValue,packet_stop]
  · change (s.mem.read8 (reg s 20 + 1)).setWidth 64 &&& 1 = _
    rw [h.refPtr,h.toLive.fin e,packed_fin]

end Quic.RefLost.ARM64
