import Proofs.QuicRecordGoneARM64Cursor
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


def initTrace (p : Buffers) : List Event :=
  [⟨p.entry+140,4,[]⟩,⟨p.entry+144,4,[]⟩]

theorem init_run (e : Loaded l a) (h : Accounted a s) :
    ∃ t, Steps (buffers a).entry (initTrace (buffers a)) s t ∧ Cursor a t 0 148 ∧
      View (buffers a) (arena a t) (account (arena a a.initial) (req a)) := by
  let p := buffers a
  let u := (s.writeReg64 (.gpr 24) (left a 0)).advancePC
  let t := scalar u 36
  have op : scalar s 35 = u := by
    change (s.writeReg64 (.gpr 24) (evalBitfield .W64 .UBFM (reg s 24) (reg s 22) 32 39)).advancePC = _
    have eq : (BitfieldOp.UBFM == BitfieldOp.UBFM) = true := by decide
    simp [u,evalBitfield,eq,show BitVec.ofNat 64 (Nat.shiftLeft 1 8 - 1) = 255#64 by decide]
    rw [show reg s 22#5 = packed a from h.detail]
    exact congrArg (fun v => (s.writeReg64 (.gpr 24) v).advancePC) (left_init a).symm
  have pcu : u.pc = p.entry + 144 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have tail := scalarStep (s := u) ⟨36,by decide⟩ (h.image e) h.running pcu trivial (.stop t)
  rw [← op] at tail
  have path := scalarStep (s := s) ⟨35,by decide⟩ (h.image e) h.running h.pc trivial tail
  have fixed : Fixed a t := by
    refine ⟨h.fixed.1,?_⟩
    intro j bound n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30
    rw [← h.fixed.2 j bound n19 n20 n21 n22 n23 n24 n25 n26 n27 n28 n29 n30]
    change ((s.regs.write 24 (left a 0)).write 25 (reg s 20 + 24)).read j = _
    simp [RegFile.read,RegFile.write,n24,n25]
  refine ⟨t,path,⟨⟨h.running,h.sp,fixed,h.saved,h.writes⟩,?_,h.base,h.recPtr,h.connPtr,
    h.ack,h.detail,?_,rfl⟩,h.view⟩
  · change u.pc + 4 = _
    rw [pcu,BitVec.add_assoc];rfl
  · change reg s 20 + 24 = _
    rw [h.recPtr,ptr_init]

end Quic.RecordGone.ARM64