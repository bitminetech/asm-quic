import Proofs.QuicTPWriteRISCV64MoveUtil

noncomputable section
namespace Quic.TPWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)

open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 8} {ptr : Address} {xs : List UInt8}

variable {x y n : Address}
def byteAdvanceLog (b : Buffers) (k : Fin 8) : List Event :=
  [⟨address b.entry (moveBase k + 10),fetchWidth (address b.entry (moveBase k + 10)) (moveBase k + 10),[]⟩,
   ⟨address b.entry (moveBase k + 12),fetchWidth (address b.entry (moveBase k + 12)) (moveBase k + 12),[]⟩,
   ⟨address b.entry (moveBase k + 14),fetchWidth (address b.entry (moveBase k + 14)) (moveBase k + 14),[]⟩,
   ⟨address b.entry (moveBase k + 16),fetchWidth (address b.entry (moveBase k + 16)) (moveBase k + 16),[]⟩]

theorem byteAdvance (e : Loaded l a) (p0 : At (a := a) l s (moveBase k + 10)) (q : Three s x y n) :
    ∃ t, Runs a (byteAdvanceLog a.b k) s t ∧ At (a := a) l t (moveBase k + (if n - 1 = 0 then 18 else 2)) ∧
      Three t (x + 1) (y + 1) (n - 1) ∧ Steady s t ∧ bytes a t = bytes a s := by
  obtain ⟨r0,p1⟩ := one_addi e p0 (src := 11) (dst := 11) (moveSite10 k).1
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) y q.src 1 (moveEnc10 k)
  let u1 := regStep l.actualEntry (moveBase k + 10) s 11 (y + 1)
  rw [(moveSite10 k).2] at p1
  change At (a := a) l u1 (moveBase k + 12) at p1
  have h0 : HasWord u1 11 (y + 1) := word_set (validReg _ (by decide)) _
  have st0 : Steady s u1 := (Steady.refl s).move (by simp [ScratchRegister,xreg])
  have m0 : bytes a u1 = bytes a s := moveMem a s _ _ _ _
  obtain ⟨r1,p2⟩ := one_addi e p1 (src := 10) (dst := 10) (moveSite12 k).1
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) x (q.dst.regKeep (by decide)) 1 (moveEnc12 k)
  let u2 := regStep l.actualEntry (moveBase k + 12) u1 10 (x + 1)
  rw [(moveSite12 k).2] at p2
  change At (a := a) l u2 (moveBase k + 14) at p2
  have h1 : HasWord u2 10 (x + 1) := word_set (validReg _ (by decide)) _
  have st1 : Steady s u2 := st0.move (by simp [ScratchRegister,xreg])
  have m1 : bytes a u2 = bytes a u1 := moveMem a u1 _ _ _ _
  obtain ⟨r2,p3⟩ := one_addi e p2 (src := 12) (dst := 12) (moveSite14 k).1
    (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) n ((q.left.regKeep (by decide)).regKeep (by decide)) (-1) (moveEnc14 k)
  rw [byteBack] at r2 p3
  let u3 := regStep l.actualEntry (moveBase k + 14) u2 12 (n - 1)
  rw [(moveSite14 k).2] at p3
  change At (a := a) l u3 (moveBase k + 16) at p3
  have h2 : HasWord u3 12 (n - 1) := word_set (validReg _ (by decide)) _
  have st2 : Steady s u3 := st1.move (by simp [ScratchRegister,xreg])
  have m2 : bytes a u3 = bytes a u2 := moveMem a u2 _ _ _ _
  have q3 : Three u3 (x + 1) (y + 1) (n - 1) :=
    ⟨h1.regKeep (by decide),(h0.regKeep (by decide)).regKeep (by decide),h2⟩
  have cut := one_branch e p3 (lhs := 12) (rhs := 0) (moveSite16 k).1 .ne (-14) _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) h2 rfl (moveEnc16 k) (moveTo16 k _) (moveEven16 k)
  have mem := m2.trans (m1.trans m0)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,(moveSite16 k).2] at cut
  rw [byteAdvanceLog,e.located.entry]
  rw [atMove10] at r0
  rw [atMove12] at r1
  rw [atMove14] at r2
  rw [atMove16] at cut
  by_cases zero : n - 1 = 0
  · rw [if_pos zero]
    simp only [if_neg (show ¬ n - 1 ≠ 0 from fun ne => ne zero)] at cut
    exact ⟨_,r0.append (r1.append (r2.append cut.1)),cut.2,q3.skip,st2.skip,
      (skipMem a u3 _ _).trans mem⟩
  · rw [if_neg zero]
    simp only [if_pos zero] at cut
    exact ⟨_,r0.append (r1.append (r2.append cut.1)),cut.2,q3.jump,st2.jump,
      (jumpMem a u3 _ _ _).trans mem⟩

end Quic.TPWrite.RISCV64
