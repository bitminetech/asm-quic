import Proofs.QuicMaybeKeyUpdateRISCV64Push
noncomputable section
namespace Quic.MaybeKeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.MaybeKeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


open Quic.HeapFree.RISCV64 (Condition branch_effect jump)
variable {off n k j dest src : Nat} {v x y d : Address}

theorem At.branch (h : At p base s t off) (e : Entry p base s perm)
    (r : HasWord t k x) (kr : ReadableReg k) (r2 : HasWord t j y) (kr2 : ReadableReg j) (cond : Condition) (imm : BitVec 13)
    (site : Certified off n (.BTYPE (imm,rx j,rx k,cond.op)))
    (dst : offset base off + sign_extend (m:=64) imm = offset base dest)
    (even : dest % 2 = 0) :
    let u := if cond.holds x y then jumped t (offset base (off+n)) (offset base dest)
      else skipped t (offset base (off+n))
    Path base t [observe (offset base off) off t] u ∧
      At p base s u (if cond.holds x y then dest else off+n) := by
  have f := stageFrame h (offset base (off+n))
  have br := branch_effect _ _ _ x y imm (rx k) (rx j) cond (stagePC h (offset base (off+n)))
    (stage_reads _ k _ kr r) (stage_reads _ j _ kr2 r2) dst (aligned e even) (e.controls _ f).1
  by_cases take : cond.holds x y
  · simp only [take,if_true] at br ⊢
    exact ⟨h.one e site _ br (read_put _ _ _),read_put _ _ _,
      accessPut (accessPut f .nextPC _ rfl) .PC _ rfl⟩
  · simp only [take,if_false] at br ⊢
    exact ⟨h.one e site _ br (read_put _ _ _),read_put _ _ _,accessPut f .PC _ rfl⟩


theorem bltu_effect (s : RAMMachine) (pc target lhs rhs : Address) (imm : BitVec 13)
    (rs1 rs2 : regidx)
    (atPC : s.regs.get? .PC = some pc)
    (left : (rX_bits rs1).run s = .ok lhs s) (right : (rX_bits rs2).run s = .ok rhs s)
    (dest : pc + sign_extend (m := 64) imm = target)
    (aligned : Sail.BitVec.access target 0 = 0#1)
    (compressed : (currentlyEnabled .Ext_Zca).run s = .ok true s) :
    (execute_BTYPE imm rs2 rs1 .BLTU).run s = .ok (.Retire_Success ())
      (if decide (lhs.toNat < rhs.toNat) then put s .nextPC target else s) := by
  have jump := permit_jump s target aligned compressed
  have cmd : zopz0zI_u lhs rhs = decide (lhs.toNat < rhs.toNat) := by
    simp only [zopz0zI_u, Sail.BitVec.toNatInt]
    change decide ((lhs.toNat : Int) < (rhs.toNat : Int)) = _
    simp
  by_cases h : lhs.toNat < rhs.toNat <;>
    simp [execute_BTYPE,run_bind,left,right,cmd,h,run_pure,run_read s .PC pc atPC,
      dest,jump,RETIRE_SUCCESS]

theorem At.bltu (h : At p base s t off) (e : Entry p base s perm)
    (r : HasWord t k x) (kr : ReadableReg k) (r2 : HasWord t j y) (kr2 : ReadableReg j) (imm : BitVec 13)
    (site : Certified off n (.BTYPE (imm,rx j,rx k,.BLTU)))
    (dst : offset base off + sign_extend (m:=64) imm = offset base dest)
    (even : dest % 2 = 0) :
    let u := if decide (x.toNat < y.toNat) then jumped t (offset base (off+n)) (offset base dest)
      else skipped t (offset base (off+n))
    Path base t [observe (offset base off) off t] u ∧
      At p base s u (if decide (x.toNat < y.toNat) then dest else off+n) := by
  have f := stageFrame h (offset base (off+n))
  have br := bltu_effect _ _ _ x y imm (rx k) (rx j) (stagePC h (offset base (off+n)))
    (stage_reads _ k _ kr r) (stage_reads _ j _ kr2 r2) dst (aligned e even) (e.controls _ f).1
  by_cases take : decide (x.toNat < y.toNat)
  · simp only [take,if_true] at br ⊢
    exact ⟨h.one e site _ br (read_put _ _ _),read_put _ _ _,
      accessPut (accessPut f .nextPC _ rfl) .PC _ rfl⟩
  · simp only [take,if_false] at br ⊢
    exact ⟨h.one e site _ br (read_put _ _ _),read_put _ _ _,accessPut f .PC _ rfl⟩

theorem At.upper (h : At p base s t 68) (e : Entry p base s perm) :
    let u := set t (offset base 72) 6 999424
    Path base t [observe (offset base 68) 68 t] u ∧ At p base s u 72 := by
  apply h.setReg e site68
  rfl

def invoked (base target : Address) (fall : Nat) (t : RAMMachine) :=
  put (put (put (stage t (offset base fall)) .nextPC target) .x1 (offset base fall)) .PC target

theorem At.invoke {target : Address} (even : target.toNat % 2 = 0) {off : Nat} {delta : BitVec 21} (h : At p base s t off) (e : Entry p base s perm)
    (site : Certified off 4 (.JAL (delta,rx 1)))
    (eq : offset base off + delta.signExtend 64 = target) :
    Path base t [observe (offset base off) off t] (invoked base target (off+4) t) := by
  have f := stageFrame h (offset base (off+4))
  have al : Sail.BitVec.access target 0 = 0#1 :=
    halfword_aligned_of_toNat _ (by omega)
  rw [← eq] at al
  have effect := jump_link delta _ _ (stagePC h (offset base (off+4))) (read_put _ _ _)
    al (e.controls _ f).1
  rw [eq] at effect
  exact h.one e site target effect ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))

theorem invokedWord {target : Address} {k fall : Nat} {v : Address} (h : HasWord t k v) (diff : xreg k ≠ .x1) :
    HasWord (invoked base target fall t) k v := by
  simpa only [HasWord,invoked,stage,read_put_other _ _ _ _ (noPC k),
    read_put_other _ _ _ _ diff,read_put_other _ _ _ _ (noNext k)] using h



end Quic.MaybeKeyUpdate.RISCV64
