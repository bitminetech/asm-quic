import Proofs.QuicOnFinRISCV64Count

noncomputable section
namespace Quic.OnFin.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.OnFin.Registered
open Quic.HkdfExtract (atByte within plus inside)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}


open Quic.HeapFree.RISCV64 (Condition branch_effect)
open Quic.FinishedMac (Outside)
open Quic.ExpandLabel (collect collect_eq)
variable {dest : Nat} {d : Address}


theorem compareCall (e : Entry p base s perm) (g : Grants p base s perm) (h : Loop p base s t 32) :
    ∃ u footprint, Path base t (callLog base s) u ∧ Frame s u (writes p s) ∧ Staged p base s u 32 ∧
      Quic.Equal.RISCV64.Entry (compareKey base s) (view p u) p.physical footprint u := by
  obtain ⟨q,run,r⟩ := saveCount e h
  have hf := r.saved
  have f := r.pos
  obtain ⟨p122,j⟩ := f.addi e hf.sp (.inr (valid 2 (by decide))) 12 (valid 12 (by decide)) 176 site122
  have hj := stagedSet j hf (by decide)
  obtain ⟨p124,k⟩ := j.addi e hj.sp (.inr (valid 2 (by decide))) 13 (valid 13 (by decide)) 184 site124
  have hk := stagedSet k hj (by decide)
  have pc : offset base 126 + (-27102 : BitVec 21).signExtend 64 = equalPC base := by
    rw [offset,BitVec.add_assoc,equalPC,BitVec.sub_eq_add_neg];rfl
  have al : (equalPC base).toNat % 2 = 0 := by
    have := e.aligned
    rw [equalPC,BitVec.toNat_sub]
    simp;omega
  obtain ⟨p126,entry,ra,frame⟩ := k.call e (-27102) site126 pc al
  obtain ⟨footprint,grant⟩ := g.compare _ frame
  refine ⟨_,footprint,run.trans (p122.trans (p124.trans p126)),
    frame,stagedCall hk,grant,?_,entry,
    (carried k (carried j r.left (by decide)) (by decide)).call (by decide),
    (carried k (carried j r.right (by decide)) (by decide)).call (by decide),
    (carried k (written j (by decide)) (by decide)).call (by decide),
    (written k (by decide)).call (by decide),ra,hk.sp.call (by decide)⟩
  change (rd p q (slot s 22)).toNat = 32
  rw [r.size]
  rfl

end Quic.OnFin.RISCV64
