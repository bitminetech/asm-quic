import Proofs.QuicDerTimeRISCV64Iteration

noncomputable section
namespace Quic.DerTime.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.DerTime.Registered
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg Condition)
open Quic.Put24.Contract (Load)

set_option maxRecDepth 30000
set_option maxHeartbeats 4500000

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def advanceLog (b : Buffers) : List Event :=
  [⟨b.entry + 154,2,[]⟩,⟨b.entry + 156,4,[]⟩,⟨b.entry + 158,2,[]⟩,⟨b.entry + 160,4,[]⟩]

theorem advance {n i : Nat} (e : Loaded load a) (hi : i < 6)
    (prior : Cursor a s n i) (stack : HasWord s 2 (frameBase a.b)) (r : Resumed a s t n i) :
    ∃ u, Runs a (advanceLog a.b) t u ∧
      Iteration a u n (i+1) (if i+1 < 6 then 104 else 164) := by
  have c := prior.resume r
  have sp : HasWord t 2 (frameBase a.b) :=
    (r.kept .x2 (by simp [ScratchRegister])).symm.trans stack
  have p0 : At (a := a) load t 154 :=
    ⟨by rw [←e.link.current]; exact r.pc,r.frame.1⟩
  obtain ⟨r0,p1⟩ := one_add e p0 (by decide) (lhs := 9) (rhs := 18) (dst := 9)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall]) _ _ c.pos c.width rfl
  rw [position_step] at r0 p1
  let u1 := regStep load.actualEntry 154 t 9 (position a.b n (i+1))
  change At (a := a) load u1 156 at p1
  obtain ⟨r1,p2⟩ := one_addi e p1 (by decide) (src := 0) (dst := 18)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall]) 0 rfl 2 rfl
  let u2 := regStep load.actualEntry 156 u1 18 2
  change At (a := a) load u2 158 at p2
  have ptr : HasWord u2 19 (a.b.field .linuxRV i) :=
    (c.ptr.regKeep (by decide)).regKeep (by decide)
  obtain ⟨r2,p3⟩ := one_addi e p2 (by decide) (src := 19) (dst := 19)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall]) _ ptr 8 rfl
  rw [show sign_extend (m := 64) (8 : BitVec 12) = 8 by rfl,field_step] at r2 p3
  let u3 := regStep load.actualEntry 158 u2 19 (a.b.field .linuxRV (i+1))
  change At (a := a) load u3 160 at p3
  have v : Cursor a u3 n (i+1) := by
    refine ⟨?_,?_,word_set (validReg _ (by decide)) _,?_,?_,?_⟩
    · exact ((word_set (n := 9) (validReg _ (by decide)) _).regKeep (by decide)).regKeep (by decide)
    · rw [count_step]
      exact (word_set (n := 18) (validReg _ (by decide)) _).regKeep (by decide)
    · exact ((c.stop.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
    · exact ((c.tag.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
    · exact ((c.out.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  have sp3 : HasWord u3 2 (frameBase a.b) :=
    ((sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)
  obtain ⟨br,last⟩ := one_branch e p3 (by decide) (lhs := 19) (rhs := 20) (target := 104)
    .ne (-56) _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    v.ptr v.stop rfl (pc_relative _ _ rfl) (by decide)
  simp only [Condition.holds,field_test _ _ _ hi,decide_eq_true_eq] at br last
  have runs := r0.append (r1.append (r2.append br))
  simp only [observe,e.width,List.cons_append,List.nil_append] at runs
  have path : Runs a (advanceLog a.b) t (if i+1 < 6 then
      jumpStep load.actualEntry 160 u3 (address load.actualEntry 104) else skipStep load.actualEntry 160 u3) := by
    unfold advanceLog
    rw [e.link.current]
    exact runs
  by_cases more : i+1 < 6
  · rw [if_pos more] at path last ⊢
    rw [if_pos more] at last
    refine ⟨_,path,⟨?_,?_,?_,?_,?_,?_⟩,r.bank,r.parsed,?_,r.frame.mem last.frame rfl,?_⟩
    · exact jump_keeps v.pos (by decide) (by decide)
    · exact jump_keeps v.width (by decide) (by decide)
    · exact jump_keeps v.ptr (by decide) (by decide)
    · exact jump_keeps v.stop (by decide) (by decide)
    · exact jump_keeps v.tag (by decide) (by decide)
    · exact jump_keeps v.out (by decide) (by decide)
    · rw [e.link.current];exact last.pc
    · exact jump_keeps sp3 (by decide) (by decide)
  · rw [if_neg more] at path last ⊢
    rw [if_neg more] at last
    refine ⟨_,path,⟨?_,?_,?_,?_,?_,?_⟩,r.bank,r.parsed,?_,r.frame.mem last.frame rfl,?_⟩
    · exact skip_keeps v.pos (by decide) (by decide)
    · exact skip_keeps v.width (by decide) (by decide)
    · exact skip_keeps v.ptr (by decide) (by decide)
    · exact skip_keeps v.stop (by decide) (by decide)
    · exact skip_keeps v.tag (by decide) (by decide)
    · exact skip_keeps v.out (by decide) (by decide)
    · rw [e.link.current];exact last.pc
    · exact skip_keeps sp3 (by decide) (by decide)

end Quic.DerTime.RISCV64
