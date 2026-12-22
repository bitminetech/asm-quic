import Proofs.QuicPeerIDOkRISCV64Ops

noncomputable section
namespace Quic.PeerIDOk.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.PeerIDOk.Registered

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HeapFree.RISCV64 (Condition branch_effect jump)

variable {off n k j dest : Nat} {v x y d : Address}

def jumped (t : RAMMachine) (fall dst : Address) :=
  put (put (stage t fall) .nextPC dst) .PC dst

def skipped (t : RAMMachine) (fall : Address) := put (stage t fall) .PC fall

theorem HasWord.jump (h : HasWord t k v) : HasWord (jumped t x y) k v := by
  simpa only [HasWord,jumped,stage,read_put_other _ _ _ _ (noPC k),
    read_put_other _ _ _ _ (noNext k)] using h

theorem HasWord.skip (h : HasWord t k v) : HasWord (skipped t x) k v := by
  simpa only [HasWord,skipped,stage,read_put_other _ _ _ _ (noPC k),
    read_put_other _ _ _ _ (noNext k)] using h

theorem stagePC (h : At p base s t off) (a : Address) :
    (stage t a).regs.get? .PC = some (offset base off) :=
  (read_put_other _ _ _ _ (by decide)).trans h.pc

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
      frame_put (frame_put f .nextPC _ rfl) .PC _ rfl⟩
  · simp only [take,if_false] at br ⊢
    exact ⟨h.one e site _ br (read_put _ _ _),read_put _ _ _,frame_put f .PC _ rfl⟩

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
      frame_put (frame_put f .nextPC _ rfl) .PC _ rfl⟩
  · simp only [take,if_false] at br ⊢
    exact ⟨h.one e site _ br (read_put _ _ _),read_put _ _ _,frame_put f .PC _ rfl⟩

theorem At.go (h : At p base s t off) (e : Entry p base s perm)
    (imm : BitVec 21) (site : Certified off n (.JAL (imm,rx 0)))
    (eq : offset base off + sign_extend (m:=64) imm = offset base dest) (even : dest % 2 = 0) :
    let u := jumped t (offset base (off+n)) (offset base dest)
    Path base t [observe (offset base off) off t] u ∧ At p base s u dest := by
  have f := stageFrame h (offset base (off+n))
  have effect := jump _ _ (offset base (off+n)) imm (stagePC h (offset base (off+n)))
    (read_put _ _ _) (by rw [eq];exact aligned e even) (e.controls _ f).1
  rw [eq] at effect
  exact ⟨h.one e site _ effect (read_put _ _ _),read_put _ _ _,
    frame_put (frame_put f .nextPC _ rfl) .PC _ rfl⟩

theorem At.ret (h : At p base s t 300) (e : Entry p base s perm)
    (ra : t.regs.get? .x1 = some (link s)) :
    let u := jumped t (offset base 302) (link s)
    Path base t [observe (offset base 300) 300 t] u ∧
      u.regs.get? .PC = some (link s) ∧ Frame s u (writes p s) := by
  have f := stageFrame h (offset base 302)
  obtain ⟨zca,cfi⟩ := e.controls _ f
  have addr : (stage t (offset base 302)).regs.get? .x1 = some (link s) :=
    (read_put_other _ _ _ _ (by decide)).trans ra
  have effect := run_link_return _ _ _ addr (read_put _ _ _) (halfword_aligned_of_toNat _ e.ret) zca cfi
  exact ⟨h.one e site300 _ effect (read_put _ _ _),read_put _ _ _,
    frame_put (frame_put f .nextPC _ rfl) .PC _ rfl⟩

def called (base : Address) (t : RAMMachine) :=
  put (put (put (stage t (offset base 238)) .nextPC (shaPC base)) .x1 (offset base 238)) .PC (shaPC base)

theorem At.call (h : At p base s t 234) (e : Entry p base s perm) :
    Path base t [observe (offset base 234) 234 t] (called base t) := by
  have f := stageFrame h (offset base 238)
  have eq : offset base 234 + (55078 : BitVec 21).signExtend 64 = shaPC base := rfl
  have al : Sail.BitVec.access (shaPC base) 0 = 0#1 :=
    halfword_aligned_of_toNat _ (by have := e.shaAlign;omega)
  have effect := jump_link (55078) _ _ (stagePC h (offset base 238)) (read_put _ _ _)
    al (e.controls _ f).1
  exact h.one e site234 (shaPC base) effect ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))

end Quic.PeerIDOk.RISCV64
