import Proofs.QuicFramesOutRISCV64CloseSites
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

def appCloseLog (b : Buffers) : List Event :=
  [⟨address b.entry 228,fetchWidth (address b.entry 228) 228,[(.read,b.connection+72,8)]⟩,
   ⟨address b.entry 232,fetchWidth (address b.entry 232) 232,[]⟩,
   ⟨address b.entry 236,fetchWidth (address b.entry 236) 236,[]⟩]

theorem appCloseScope (e : Loaded l a) : Scoped .linuxRV a.b (appCloseLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 228)
    (by change 228 + _ ≤ 1012;have := (fw 228).2;omega) (fw 228).1 (singleAccess
      (x := (.read,a.b.connection+72,8)) (show reads .linuxRV a.b (a.b.connection+72) 8 from .inl (flagRange g).1))) ?_
  refine Scoped.cons (g.observed (d := 232)
    (by change 232 + _ ≤ 1012;have := (fw 232).2;omega) (fw 232).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 236)
    (by change 236 + _ ≤ 1012;have := (fw 236).2;omega) (fw 236).1 noAccess) ?_
  exact .empty

theorem appClose (e : Loaded l a) (h : Active l a s 228 n) {flags : Address}
    (data : guardWord a.b s a = flags) :
    ∃ t, Path engine .linuxRV a.b (appCloseLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if flags &&& 1024 = 0 then 274 else 240) n := by
  have p0 := h.atSite
  have a0 := h
  have ok : canRead a.b (a.b.connection+72) 8 :=
    ⟨by decide,(flagRange e.geometry).2,.inl (flagRange e.geometry).1⟩
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 9) (dst := 5) (by decide +kernel)
    (inst228 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.connection 72 rfl (a.b.connection+72) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  unfold guardWord at data
  rw [data] at r0 p1
  let u1 := regStep l.actualEntry 228 s 5 (flags)
  change At (a := a) l u1 232 at p1
  have a1 : Active l a u1 232 n := a0.regNext p1 (by decide)
  have val1 : HasWord u1 5 (flags) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_andi e p1 (src := 5) (dst := 5) (by decide +kernel)
    (inst232 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ val1 1024 rfl
  let u2 := regStep l.actualEntry 232 u1 5 (flags &&& 1024)
  change At (a := a) l u2 236 at p2
  have a2 : Active l a u2 236 n := a1.regNext p2 (by decide)
  have val2 : HasWord u2 5 (flags &&& 1024) := word_set (validReg _ (by decide)) _
  have branch := one_branch e p2 (lhs := 5) (rhs := 0) (target := 274) (by decide +kernel)
    (inst236 u2 (e.controls _ p2.frame).2.2) .eq 38 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) val2 rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have head : Path engine .linuxRV a.b
      [⟨address l.actualEntry 228,fetchWidth (address l.actualEntry 228) 228,[(.read,a.b.connection+72,8)]⟩,
       ⟨address l.actualEntry 232,fetchWidth (address l.actualEntry 232) 232,[]⟩] s u2 := by
    have first := r0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 228,fetchWidth (address l.actualEntry 228) 228,
      [(.read,reg s .x9+72,8)]⟩] s u1 at first
    have base : reg s .x9 = a.b.connection := by
      have start : s.regs.get? .x9 = some a.b.connection := h.connection
      simp [reg,start]
    rw [base] at first
    exact first.append (r1.path)
  have test : Condition.eq.holds (flags &&& 1024) 0 =
      decide (flags &&& 1024 = 0) := by rfl
  simp only [test] at branch
  rw [appCloseLog,e.located.entry]
  by_cases take : flags &&& 1024 = 0
  · simp only [decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.jumpNext branch.2⟩
  · simp only [decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.skipNext branch.2⟩

def spaceLog (b : Buffers) : List Event :=
  [⟨address b.entry 240,fetchWidth (address b.entry 240) 240,[]⟩,
   ⟨address b.entry 242,fetchWidth (address b.entry 242) 242,[]⟩]

theorem spaceScope (e : Loaded l a) : Scoped .linuxRV a.b (spaceLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 240)
    (by change 240 + _ ≤ 1012;have := (fw 240).2;omega) (fw 240).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 242)
    (by change 242 + _ ≤ 1012;have := (fw 242).2;omega) (fw 242).1 noAccess) ?_
  exact .empty

theorem spaceGuard (e : Loaded l a) (h : Active l a s 240 n) :
    ∃ t, Path engine .linuxRV a.b (spaceLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if a.b.space ≠ 2 then 250 else 246) n := by
  have eq : BitVec.ofNat 64 a.b.space = 2 ↔ a.b.space = 2 := by
    have small := e.geometry.space
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  obtain ⟨lit,p1⟩ := one_addi e h.atSite (src := 0) (dst := 6) (by decide +kernel)
    (inst240 s (e.controls _ h.atSite.frame).2.1)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 2 rfl
  let u := regStep l.actualEntry 240 s 6 2
  change At (a := a) l u 242 at p1
  have hu : Active l a u 242 n := h.regNext p1 (by decide)
  have testVal : HasWord u 6 2 := word_set (validReg _ (by decide)) _
  have branch := one_branch e p1 (lhs := 18) (rhs := 6) (target := 250) (by decide +kernel)
    (inst242 u (e.controls _ p1.frame).2.2) .ne 8 _ 2 (.inr (validReg _ (by decide)))
    (.inr (validReg _ (by decide))) hu.space testVal rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,ne_eq,eq] at branch
  rw [spaceLog,e.located.entry]
  by_cases take : a.b.space ≠ 2
  · simp [take] at branch ⊢
    exact ⟨_,lit.path.append branch.1.path,rfl,hu.jumpNext branch.2⟩
  · simp [take] at branch ⊢
    exact ⟨_,lit.path.append branch.1.path,rfl,hu.skipNext branch.2⟩

end Quic.FramesOut.RISCV64
