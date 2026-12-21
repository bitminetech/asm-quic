import Proofs.QuicFramesOutRISCV64AckSites
import Proofs.QuicFramesOutRISCV64MoveUtil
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

def CountReg (s : RAMMachine) (v : Address) := HasWord s 5 v

theorem ackRange {p : Profile} {b : Buffers} (g : Geometry p b) :
    inside b.state b.sprec 8 ∧ b.sprec.toNat%8 = 0 :=
  ⟨by simpa using g.spaceRead (i := 0) (by decide),
   by simpa using g.spaceAligned (i := 0) (by decide) (by decide)⟩

def ackNowLog (b : Buffers) : List Event :=
  [⟨address b.entry 82,fetchWidth (address b.entry 82) 82,[(.read,b.sprec,8)]⟩,
   ⟨address b.entry 86,fetchWidth (address b.entry 86) 86,[]⟩,
   ⟨address b.entry 90,fetchWidth (address b.entry 90) 90,[]⟩]

theorem ackNowScope (e : Loaded l a) : Scoped .linuxRV a.b (ackNowLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 82)
    (by change 82 + _ ≤ 1012;have := (fw 82).2;omega) (fw 82).1 (singleAccess
      (x := (.read,a.b.sprec,8)) (show reads .linuxRV a.b (a.b.sprec) 8 from .inl (ackRange g).1))) ?_
  refine Scoped.cons (g.observed (d := 86)
    (by change 86 + _ ≤ 1012;have := (fw 86).2;omega) (fw 86).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 90)
    (by change 90 + _ ≤ 1012;have := (fw 90).2;omega) (fw 90).1 noAccess) ?_
  exact .empty

theorem ackNow (e : Loaded l a) (h : Active l a s 82 n) {flags : Address}
    (data : mappedBytes (mapping a s) a.b.sprec 8 = flags) :
    ∃ t, Path engine .linuxRV a.b (ackNowLog a.b) s t ∧ t.mem = s.mem ∧ (∀ v, CountReg s v → CountReg t v) ∧
      Active l a t (if flags &&& 16 ≠ 0 then 142 else 94) n := by
  have p0 := h.atSite
  have a0 := h
  have ok : canRead a.b (a.b.sprec) 8 :=
    ⟨by decide,(ackRange e.geometry).2,.inl (ackRange e.geometry).1⟩
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 24) (dst := 6) (by decide +kernel)
    (inst82 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.sprec 0 rfl a.b.sprec (BitVec.add_zero _) ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [data] at r0 p1
  let u1 := regStep l.actualEntry 82 s 6 (flags)
  change At (a := a) l u1 86 at p1
  have a1 : Active l a u1 86 n := a0.regNext p1 (by decide)
  have val1 : HasWord u1 6 (flags) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_andi e p1 (src := 6) (dst := 6) (by decide +kernel)
    (inst86 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ val1 16 rfl
  let u2 := regStep l.actualEntry 86 u1 6 (flags &&& 16)
  change At (a := a) l u2 90 at p2
  have a2 : Active l a u2 90 n := a1.regNext p2 (by decide)
  have val2 : HasWord u2 6 (flags &&& 16) := word_set (validReg _ (by decide)) _
  have branch := one_branch e p2 (lhs := 6) (rhs := 0) (target := 142) (by decide +kernel)
    (inst90 u2 (e.controls _ p2.frame).2.2) .ne 52 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) val2 rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have head : Path engine .linuxRV a.b
      [⟨address l.actualEntry 82,fetchWidth (address l.actualEntry 82) 82,[(.read,a.b.sprec,8)]⟩,
       ⟨address l.actualEntry 86,fetchWidth (address l.actualEntry 86) 86,[]⟩] s u2 := by
    have first := r0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 82,fetchWidth (address l.actualEntry 82) 82,
      [(.read,reg s .x24,8)]⟩] s u1 at first
    have base : reg s .x24 = a.b.sprec := by
      have start : s.regs.get? .x24 = some a.b.sprec := h.sprec
      simp [reg,start]
    rw [base] at first
    exact first.append (r1.path)
  have test : Condition.ne.holds (flags &&& 16) 0 =
      decide (flags &&& 16 ≠ 0) := by
    simp [Condition.holds,ne_eq]
  simp only [test] at branch
  rw [ackNowLog,e.located.entry]
  by_cases take : flags &&& 16 ≠ 0
  · simp only [decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,(fun _ h => HasWord.jump (HasWord.regKeep (HasWord.regKeep h (by decide)) (by decide))),a2.jumpNext branch.2⟩
  · simp only [decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,(fun _ h => HasWord.skip (HasWord.regKeep (HasWord.regKeep h (by decide)) (by decide))),a2.skipNext branch.2⟩

def ackSpaceLog (b : Buffers) : List Event :=
  [⟨address b.entry 98,fetchWidth (address b.entry 98) 98,[]⟩,
   ⟨address b.entry 100,fetchWidth (address b.entry 100) 100,[]⟩]

theorem ackSpaceScope (e : Loaded l a) : Scoped .linuxRV a.b (ackSpaceLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 98)
    (by change 98 + _ ≤ 1012;have := (fw 98).2;omega) (fw 98).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 100)
    (by change 100 + _ ≤ 1012;have := (fw 100).2;omega) (fw 100).1 noAccess) ?_
  exact .empty

theorem ackSpace (e : Loaded l a) (h : Active l a s 98 n) :
    ∃ t, Path engine .linuxRV a.b (ackSpaceLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if a.b.space ≠ 2 then 142 else 104) n := by
  have eq : BitVec.ofNat 64 a.b.space = 2 ↔ a.b.space = 2 := by
    have small := e.geometry.space
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  obtain ⟨lit,p1⟩ := one_addi e h.atSite (src := 0) (dst := 6) (by decide +kernel)
    (inst98 s (e.controls _ h.atSite.frame).2.1)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 2 rfl
  let u := regStep l.actualEntry 98 s 6 2
  change At (a := a) l u 100 at p1
  have hu : Active l a u 100 n := h.regNext p1 (by decide)
  have testVal : HasWord u 6 2 := word_set (validReg _ (by decide)) _
  have branch := one_branch e p1 (lhs := 18) (rhs := 6) (target := 142) (by decide +kernel)
    (inst100 u (e.controls _ p1.frame).2.2) .ne 42 _ 2 (.inr (validReg _ (by decide)))
    (.inr (validReg _ (by decide))) hu.space testVal rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,ne_eq,eq] at branch
  rw [ackSpaceLog,e.located.entry]
  by_cases take : a.b.space ≠ 2
  · simp [take] at branch ⊢
    exact ⟨_,lit.path.append branch.1.path,rfl,hu.jumpNext branch.2⟩
  · simp [take] at branch ⊢
    exact ⟨_,lit.path.append branch.1.path,rfl,hu.skipNext branch.2⟩

end Quic.FramesOut.RISCV64
