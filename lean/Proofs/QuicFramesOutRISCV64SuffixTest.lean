import Proofs.QuicFramesOutRISCV64ZeroSites
import Proofs.QuicFramesOutWord

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

def suffixTestLog (b : Buffers) : List Event :=
  [⟨address b.entry 366,fetchWidth (address b.entry 366) 366,[(.read,b.connection+72,8)]⟩,
   ⟨address b.entry 370,fetchWidth (address b.entry 370) 370,[]⟩,
   ⟨address b.entry 374,fetchWidth (address b.entry 374) 374,[]⟩]

theorem suffixTestScope (e : Loaded l a) : Scoped .linuxRV a.b (suffixTestLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 366)
    (by change 366 + _ ≤ 1012;have := (fw 366).2;omega) (fw 366).1 (singleAccess
      (x := (.read,a.b.connection+72,8)) (show reads .linuxRV a.b (a.b.connection+72) 8 from .inl (flagRange g).1))) ?_
  refine Scoped.cons (g.observed (d := 370)
    (by change 370 + _ ≤ 1012;have := (fw 370).2;omega) (fw 370).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 374)
    (by change 374 + _ ≤ 1012;have := (fw 374).2;omega) (fw 374).1 noAccess) ?_
  exact .empty

theorem suffixTest (e : Loaded l a) (h : Active l a s 366 n) {flags : Address}
    (data : guardWord a.b s a = flags) :
    ∃ t, Path engine .linuxRV a.b (suffixTestLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if flags &&& 1024 ≠ 0 then 384 else 378) n := by
  have p0 := h.atSite
  have a0 := h
  have ok : canRead a.b (a.b.connection+72) 8 :=
    ⟨by decide,(flagRange e.geometry).2,.inl (flagRange e.geometry).1⟩
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 9) (dst := 5) (by decide +kernel)
    (inst366 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.connection 72 rfl (a.b.connection+72) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  unfold guardWord at data
  rw [data] at r0 p1
  let u1 := regStep l.actualEntry 366 s 5 (flags)
  change At (a := a) l u1 370 at p1
  have a1 : Active l a u1 370 n := a0.regNext p1 (by decide)
  have val1 : HasWord u1 5 (flags) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_andi e p1 (src := 5) (dst := 5) (by decide +kernel)
    (inst370 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ val1 1024 rfl
  let u2 := regStep l.actualEntry 370 u1 5 (flags &&& 1024)
  change At (a := a) l u2 374 at p2
  have a2 : Active l a u2 374 n := a1.regNext p2 (by decide)
  have val2 : HasWord u2 5 (flags &&& 1024) := word_set (validReg _ (by decide)) _
  have branch := one_branch e p2 (lhs := 5) (rhs := 0) (target := 384) (by decide +kernel)
    (inst374 u2 (e.controls _ p2.frame).2.2) .ne 10 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) val2 rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have head : Path engine .linuxRV a.b
      [⟨address l.actualEntry 366,fetchWidth (address l.actualEntry 366) 366,[(.read,a.b.connection+72,8)]⟩,
       ⟨address l.actualEntry 370,fetchWidth (address l.actualEntry 370) 370,[]⟩] s u2 := by
    have first := r0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 366,fetchWidth (address l.actualEntry 366) 366,
      [(.read,reg s .x9+72,8)]⟩] s u1 at first
    have base : reg s .x9 = a.b.connection := by
      have start : s.regs.get? .x9 = some a.b.connection := h.connection
      simp [reg,start]
    rw [base] at first
    exact first.append (r1.path)
  have test : Condition.ne.holds (flags &&& 1024) 0 =
      decide (flags &&& 1024 ≠ 0) := by
    simp [Condition.holds,ne_eq]
  simp only [test] at branch
  rw [suffixTestLog,e.located.entry]
  by_cases take : flags &&& 1024 ≠ 0
  · simp only [decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.jumpNext branch.2⟩
  · simp only [decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.skipNext branch.2⟩

end Quic.FramesOut.RISCV64
