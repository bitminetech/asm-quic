import Proofs.QuicFramesOutRISCV64CryptoRoomSites

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 12000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.HeapFree.RISCV64 (Condition)
variable {n : Nat}

def cryptoRoomLog (b : Buffers) : List Event :=
  [⟨address b.entry 512,fetchWidth (address b.entry 512) 512,[]⟩,
   ⟨address b.entry 516,fetchWidth (address b.entry 516) 516,[]⟩,
   ⟨address b.entry 518,fetchWidth (address b.entry 518) 518,[]⟩]

theorem cryptoRoomScope (e : Loaded l a) : Scoped .linuxRV a.b (cryptoRoomLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 512)
    (by change 512 + _ ≤ 1012;have := (fw 512).2;omega) (fw 512).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 516)
    (by change 516 + _ ≤ 1012;have := (fw 516).2;omega) (fw 516).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 518)
    (by change 518 + _ ≤ 1012;have := (fw 518).2;omega) (fw 518).1 noAccess) ?_
  exact .empty

theorem cryptoRoom (e : Loaded l a) (h : Active l a s 512 n) (fit : a.b.start + n ≤ 1184) :
    ∃ t, Path engine .linuxRV a.b (cryptoRoomLog a.b) s t ∧ t.mem = s.mem ∧
      HasWord t 7 (a.b.limit - a.b.atByte n) ∧ HasWord t 28 11 ∧
      Active l a t (if 1184 - (a.b.start + n) ≤ 11 then 794 else 522) n := by
  have p0 := h.atSite
  have a0 := h
  obtain ⟨r0,p1⟩ := one_sub e p0 (lhs := 20) (rhs := 19) (dst := 7) (by decide +kernel)
    (inst512 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h.limit h.cursor rfl
  let u1 := regStep l.actualEntry 512 s 7 (a.b.limit - a.b.atByte n)
  change At (a := a) l u1 516 at p1
  have a1 : Active l a u1 516 n := a0.regNext p1 (by decide)
  have val1 : HasWord u1 7 (a.b.limit - a.b.atByte n) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_addi e p1 (src := 0) (dst := 28) (by decide +kernel)
    (inst516 u1 (e.controls _ p1.frame).2.1)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 11 rfl
  let u2 := regStep l.actualEntry 516 u1 28 (11)
  change At (a := a) l u2 518 at p2
  have a2 : Active l a u2 518 n := a1.regNext p2 (by decide)
  have val2 : HasWord u2 28 (11) := word_set (validReg _ (by decide)) _
  have left : HasWord u2 7 (a.b.limit - a.b.atByte n) := val1.regKeep (by decide)
  have branch := one_bgeu e p2 (lhs := 28) (rhs := 7) (target := 794) (by decide +kernel)
    (inst518 u2 (e.controls _ p2.frame).2.2) 276 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) val2 left rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have head : Path engine .linuxRV a.b
      [⟨address l.actualEntry 512,fetchWidth (address l.actualEntry 512) 512,[]⟩,
       ⟨address l.actualEntry 516,fetchWidth (address l.actualEntry 516) 516,[]⟩] s u2 := by
    exact r0.path.append (r1.path)
  have test : decide ((a.b.limit - a.b.atByte n).toNat ≤ (11 : Address).toNat) =
      decide (1184 - (a.b.start + n) ≤ 11) := by rw [roomNat fit];rfl
  simp only [test] at branch
  rw [cryptoRoomLog,e.located.entry]
  by_cases take : 1184 - (a.b.start + n) ≤ 11
  · simp only [decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,left.jump,val2.jump,a2.jumpNext branch.2⟩
  · simp only [decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,left.skip,val2.skip,a2.skipNext branch.2⟩

end Quic.FramesOut.RISCV64
