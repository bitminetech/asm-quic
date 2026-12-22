import Proofs.QuicMessageHashRISCV64Ops

noncomputable section
namespace Quic.MessageHash.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.MessageHash.Registered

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
    (r : HasWord t k x) (kr : ValidReg k) (cond : Condition) (imm : BitVec 13)
    (site : Certified off n (.BTYPE (imm,rx 0,rx k,cond.op)))
    (dst : offset base off + sign_extend (m:=64) imm = offset base dest)
    (even : dest % 2 = 0) :
    let u := if cond.holds x 0 then jumped t (offset base (off+n)) (offset base dest)
      else skipped t (offset base (off+n))
    Path base t [observe (offset base off) off t] u ∧
      At p base s u (if cond.holds x 0 then dest else off+n) := by
  have f := stageFrame h (offset base (off+n))
  have br := branch_effect _ _ _ x 0 imm (rx k) (rx 0) cond (stagePC h (offset base (off+n)))
    (stage_reads _ k _ (.inr kr) r) rfl dst (aligned e even) (e.controls _ f).1
  by_cases take : cond.holds x 0
  · simp only [take,if_true] at br ⊢
    exact ⟨h.one e site _ br (read_put _ _ _),read_put _ _ _,
      frame_put (frame_put f .nextPC _ rfl) .PC _ rfl⟩
  · simp only [take,if_false] at br ⊢
    exact ⟨h.one e site _ br (read_put _ _ _),read_put _ _ _,frame_put f .PC _ rfl⟩

theorem At.backward (h : At p base s t 138) (e : Entry p base s perm) :
    let u := jumped t (offset base 140) (offset base 122)
    Path base t [observe (offset base 138) 138 t] u ∧ At p base s u 122 := by
  have f := stageFrame h (offset base 140)
  have eq : offset base 138 + sign_extend (m:=64) (-16 : BitVec 21) = offset base 122 := by
    rw [offset,BitVec.add_assoc];rfl
  have effect := jump _ _ (offset base 140) (-16) (stagePC h (offset base 140))
    (read_put _ _ _) (by rw [eq];exact aligned e (by decide)) (e.controls _ f).1
  rw [eq] at effect
  exact ⟨h.one e site138 _ effect (read_put _ _ _),read_put _ _ _,
    frame_put (frame_put f .nextPC _ rfl) .PC _ rfl⟩

theorem At.ret (h : At p base s t 176) (e : Entry p base s perm)
    (ra : t.regs.get? .x1 = some (link s)) :
    let u := jumped t (offset base 178) (link s)
    Path base t [observe (offset base 176) 176 t] u ∧
      u.regs.get? .PC = some (link s) ∧ Frame s u (writes p s) := by
  have f := stageFrame h (offset base 178)
  obtain ⟨zca,cfi⟩ := e.controls _ f
  have addr : (stage t (offset base 178)).regs.get? .x1 = some (link s) :=
    (read_put_other _ _ _ _ (by decide)).trans ra
  have effect := run_link_return _ _ _ addr (read_put _ _ _) (halfword_aligned_of_toNat _ e.ret) zca cfi
  exact ⟨h.one e site176 _ effect (read_put _ _ _),read_put _ _ _,
    frame_put (frame_put f .nextPC _ rfl) .PC _ rfl⟩

def called (base : Address) (t : RAMMachine) :=
  put (put (put (stage t (offset base 34)) .nextPC (hashPC base)) .x1 (offset base 34)) .PC (hashPC base)

theorem At.call (h : At p base s t 30) (e : Entry p base s perm) :
    Path base t [observe (offset base 30) 30 t] (called base t) := by
  have f := stageFrame h (offset base 34)
  have eq : offset base 30 + (-7870 : BitVec 21).signExtend 64 = hashPC base := rfl
  have al : Sail.BitVec.access (hashPC base) 0 = 0#1 :=
    halfword_aligned_of_toNat _ (by have := e.hashAlign;omega)
  have effect := jump_link (-7870) _ _ (stagePC h (offset base 34)) (read_put _ _ _)
    al (e.controls _ f).1
  exact h.one e site30 (hashPC base) effect ((read_put_other _ _ _ _ (by decide)).trans (read_put _ _ _))

end Quic.MessageHash.RISCV64
