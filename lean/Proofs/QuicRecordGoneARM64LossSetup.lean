import Proofs.QuicRecordGoneARM64LossRead
import Proofs.QuicRecordGoneGeometry

namespace Quic.RecordGone.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RecordGone.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


def lossTrace (p : Buffers) (pr : Profile) : List Event :=
  [⟨p.entry+180,4,[]⟩,⟨p.entry+184,4,[]⟩,⟨p.entry+188,4,[(.write,p.arg pr+8,16)]⟩]

theorem loss_run (e : Loaded l a) {i : Nat} (h : Prepared a s i 180) :
    ∃ t, Steps (buffers a).entry (lossTrace (buffers a) os.profile) s t ∧
      LossArgs a t i ∧ View (buffers a) (arena a t) (arena a s) := by
  let p := buffers a
  let u := scalar s 45
  let v := (u.writeReg64 (.gpr 10) (pn a)).advancePC
  let t := scalar v 47
  have op : scalar u 46 = v := by
    change (u.writeReg64 (.gpr 10) (evalBitfield .W64 .UBFM (reg u 10) (reg u 22) 16 23)).advancePC = _
    have eq : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := by decide
    simp [v,evalBitfield,eq,show BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1) = 255#64 by decide]
    rw [show reg u 22#5 = packed a from h.detail]
    exact congrArg (fun v => (u.writeReg64 (.gpr 10) v).advancePC) (index_bits a)
  have pc : s.pc = p.entry + 180 := h.pc
  have pcu : u.pc = p.entry + 184 := by
    change s.pc + 4 = _
    rw [pc,BitVec.add_assoc];rfl
  have pcv : v.pc = p.entry + 188 := by
    change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  have pct : t.pc = p.entry + 192 := by
    change v.pc + 4 = _
    rw [pcv,BitVec.add_assoc];rfl
  have fixed : Fixed a v := by
    refine ⟨h.fixed.1,?_⟩
    intro j bound n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    have n9 : j ≠ 9#5 := by intro hj; subst j; contradiction
    have n10 : j ≠ 10#5 := by intro hj; subst j; contradiction
    rw [← h.fixed.2 j bound n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change ((s.regs.write 9 (reg s 19 - reg s 27)).write 10 (pn a)).read j = _
    simp [RegFile.read,RegFile.write,n9,n10]
  have hv : Prepared a v i 188 :=
    ⟨⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,pcv,h.base,h.recPtr,h.connPtr,h.ack,h.detail,
      h.cursor,h.remaining⟩,h.stateArg,h.requestArg,h.first⟩
  have arg : reg v 1 = p.arg os.profile := hv.requestArg
  have mid : reg v 1 + 8 + 8 = localWord p 16 := by
    rw [arg,BitVec.add_assoc];exact slot16 _ _
  have grant : Grant v 47 := by
    change s.mem.canWrite (reg v 1 + 8) 8 = true ∧ s.mem.canWrite (reg v 1 + 8 + 8) 8 = true
    rw [mid,arg,slot8,h.writes.writeable,h.writes.writeable]
    exact ⟨e.writable _ _ (.inr (stack_room e.geometry 104 8 (by decide) (by decide))),
           e.writable _ _ (.inr (stack_room e.geometry 112 8 (by decide) (by decide)))⟩
  have mem : t.mem = pair p v.mem (conn a) (pn a) := by
    change (v.mem.write64 (reg v 1 + 8) (reg s 19 - reg s 27)).write64 (reg v 1 + 8 + 8) (pn a) = _
    rw [mid,arg,slot8,h.connPtr,h.base,connOffset];rfl
  refine ⟨t,?_,store_pair (s := v) (t := t) e hv mem (fun _ => rfl) pct rfl rfl fixed⟩
  have tail := scalarStep (s := v) ⟨47,by decide⟩ (hv.image e) h.running pcv grant (.stop t)
  rw [← op] at tail
  have path := scalarStep (s := s) ⟨45,by decide⟩ (h.image e) h.running pc trivial
    (scalarStep (s := u) ⟨46,by decide⟩ (h.image e) h.running pcu trivial tail)
  simpa only [lossTrace,observe,op,arg] using path

end Quic.RecordGone.ARM64