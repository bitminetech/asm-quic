import Proofs.QuicRefAckedARM64Offset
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




structure Params (a : Invocation os) (s : State) : Prop extends Selected a s where
  pc : AtSite a s 100
  startValue : reg s 1 = (packet a).start
  lengthValue : reg s 2 = (packet a).length
  finValue : reg s 3 = (packet a).fin

def paramTrace (p : Buffers) (ref : Address) : List Event :=
  [⟨p.entry+88,4,[(.read,ref+14,2)]⟩,⟨p.entry+92,4,[(.read,ref+1,1)]⟩,⟨p.entry+96,4,[]⟩]

theorem param_run (e : Loaded l a) (h : OffsetReady a s) :
    ∃ t, Steps (buffers a).entry (paramTrace (buffers a) (frameRef a)) s t ∧ Params a t := by
  let p := buffers a
  let u := scalar s 22
  let v := scalar u 23
  let t := scalar v 24
  have loc : s.pc = p.entry + 88 := h.pc
  have pc1 : u.pc = p.entry + 92 := by
    change s.pc + 4 = _
    rw [loc,BitVec.add_assoc];rfl
  have pc2 : v.pc = p.entry + 96 := by
    change u.pc + 4 = _
    rw [pc1,BitVec.add_assoc];rfl
  have gr : Grant s 22 := by
    change s.mem.canRead (reg s 20 + 14) 2 = true
    rw [h.refPtr]
    exact h.stack.readable _ _ (e.readable _ _ (.inl (ref_scope e 14 2 (by decide) (by decide))))
  have gf : Grant u 23 := by
    change s.mem.canRead (reg s 20 + 1) 1 = true
    rw [h.refPtr]
    exact h.stack.readable _ _ (e.readable _ _ (.inl (ref_scope e 1 1 (by decide) (by decide))))
  have image := h.image e
  have path := scalarStep (s := s) ⟨22,by decide⟩ image h.running loc gr
    (scalarStep (s := u) ⟨23,by decide⟩ image h.running pc1 gf
      (scalarStep (s := v) ⟨24,by decide⟩ image h.running pc2 trivial (.stop t)))
  have ptr : reg u 20 = frameRef a := h.refPtr
  refine ⟨t,by simpa only [paramTrace,observe,ptr,h.refPtr] using path,
    ⟨⟨h.running,h.sp,?_,h.saved,h.writes⟩,h.base,h.refPtr,h.stack,h.result,h.first⟩,
    ?_,h.startValue,?_,?_⟩
  · refine ⟨h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n29 n30
    have n2 : j ≠ 2#5 := by intro hj;subst j;exact (by decide : ¬ 18 ≤ (2#5).toNat) hi
    have n3 : j ≠ 3#5 := by intro hj;subst j;exact (by decide : ¬ 18 ≤ (3#5).toNat) hi
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30]
    change (((s.regs.write 2 ((s.mem.read16 (reg s 20+14)).setWidth 64)).write 3
      ((u.mem.read8 (reg u 20+1)).setWidth 64)).write 3 (reg v 3 &&& 1)).read j = _
    simp [RegFile.read,RegFile.write,n2,n3]
  · change v.pc + 4 = p.entry + 100
    rw [pc2,BitVec.add_assoc];rfl
  · change (s.mem.read16 (reg s 20 + 14)).setWidth 64 = _
    rw [h.refPtr,h.toSelected.length e]
  · change (s.mem.read8 (reg s 20 + 1)).setWidth 64 &&& 1 = _
    rw [h.refPtr,h.toSelected.fin e,packed_fin]

end Quic.RefAcked.ARM64
