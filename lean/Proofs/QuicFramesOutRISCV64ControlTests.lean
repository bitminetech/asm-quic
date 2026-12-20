import Proofs.QuicFramesOutGuard
import Proofs.QuicFramesOutRISCV64GuardSites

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

def guardWord (b : Buffers) (s : RAMMachine) (a : Invocation) :=
  mappedBytes (mapping a s) (b.connection+72) 8

theorem flagRange {p : Quic.Put24.Contract.Profile} {b : Buffers} (g : Geometry p b) :
    Quic.HeapFree.Registered.inside b.state (b.connection+72) 8 ∧ (b.connection+72).toNat%8 = 0 :=
  ⟨g.connectionRead (i := 72) (by decide),g.connAligned (i := 72) (by decide) (by decide)⟩

def flagCloseLog (b : Buffers) : List Event :=
  [⟨address b.entry 206,fetchWidth (address b.entry 206) 206,[(.read,b.connection+72,8)]⟩,
   ⟨address b.entry 210,fetchWidth (address b.entry 210) 210,[]⟩,
   ⟨address b.entry 214,fetchWidth (address b.entry 214) 214,[]⟩]

theorem flagCloseScope (e : Loaded l a) : Scoped .linuxRV a.b (flagCloseLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 206)
    (by change 206 + _ ≤ 1012;have := (fw 206).2;omega) (fw 206).1 (singleAccess
      (x := (.read,a.b.connection+72,8)) (show reads .linuxRV a.b (a.b.connection+72) 8 from .inl (flagRange g).1))) ?_
  refine Scoped.cons (g.observed (d := 210)
    (by change 210 + _ ≤ 1012;have := (fw 210).2;omega) (fw 210).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 214)
    (by change 214 + _ ≤ 1012;have := (fw 214).2;omega) (fw 214).1 noAccess) ?_
  exact .empty

theorem flagClose (e : Loaded l a) (h : Active l a s 206 n) {flags : Address}
    (data : guardWord a.b s a = flags) :
    ∃ t, Path engine .linuxRV a.b (flagCloseLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if flags &&& 512 = 0 then 970 else 218) n := by
  have p0 := h.atSite
  have a0 := h
  have ok : canRead a.b (a.b.connection+72) 8 :=
    ⟨by decide,(flagRange e.geometry).2,.inl (flagRange e.geometry).1⟩
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 9) (dst := 5) (by decide +kernel)
    (inst206 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.connection 72 rfl (a.b.connection+72) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  unfold guardWord at data
  rw [data] at r0 p1
  let u1 := regStep l.actualEntry 206 s 5 (flags)
  change At (a := a) l u1 210 at p1
  have a1 : Active l a u1 210 n := a0.regNext p1 (by decide)
  have val1 : HasWord u1 5 (flags) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_andi e p1 (src := 5) (dst := 5) (by decide +kernel)
    (inst210 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ val1 512 rfl
  let u2 := regStep l.actualEntry 210 u1 5 (flags &&& 512)
  change At (a := a) l u2 214 at p2
  have a2 : Active l a u2 214 n := a1.regNext p2 (by decide)
  have val2 : HasWord u2 5 (flags &&& 512) := word_set (validReg _ (by decide)) _
  have branch := one_branch e p2 (lhs := 5) (rhs := 0) (target := 970) (by decide +kernel)
    (inst214 u2 (e.controls _ p2.frame).2.2) .eq 756 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) val2 rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have head : Path engine .linuxRV a.b
      [⟨address l.actualEntry 206,fetchWidth (address l.actualEntry 206) 206,[(.read,a.b.connection+72,8)]⟩,
       ⟨address l.actualEntry 210,fetchWidth (address l.actualEntry 210) 210,[]⟩] s u2 := by
    have first := r0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 206,fetchWidth (address l.actualEntry 206) 206,
      [(.read,reg s .x9+72,8)]⟩] s u1 at first
    have base : reg s .x9 = a.b.connection := by
      have start : s.regs.get? .x9 = some a.b.connection := h.connection
      simp [reg,start]
    rw [base] at first
    exact first.append (r1.path)
  have test : Condition.eq.holds (flags &&& 512) 0 =
      decide (flags &&& 512 = 0) := by rfl
  simp only [test] at branch
  rw [flagCloseLog,e.located.entry]
  by_cases take : flags &&& 512 = 0
  · simp only [decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.jumpNext branch.2⟩
  · simp only [decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.skipNext branch.2⟩

def roomCloseLog (b : Buffers) : List Event :=
  [⟨address b.entry 218,fetchWidth (address b.entry 218) 218,[]⟩,
   ⟨address b.entry 222,fetchWidth (address b.entry 222) 222,[]⟩,
   ⟨address b.entry 224,fetchWidth (address b.entry 224) 224,[]⟩]

theorem roomCloseScope (e : Loaded l a) : Scoped .linuxRV a.b (roomCloseLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 218)
    (by change 218 + _ ≤ 1012;have := (fw 218).2;omega) (fw 218).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 222)
    (by change 222 + _ ≤ 1012;have := (fw 222).2;omega) (fw 222).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 224)
    (by change 224 + _ ≤ 1012;have := (fw 224).2;omega) (fw 224).1 noAccess) ?_
  exact .empty

theorem roomClose (e : Loaded l a) (h : Active l a s 218 n) (fit : a.b.start + n ≤ 1184) :
    ∃ t, Path engine .linuxRV a.b (roomCloseLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if 1184 - (a.b.start + n) < 24 then 970 else 228) n := by
  have p0 := h.atSite
  have a0 := h
  obtain ⟨r0,p1⟩ := one_sub e p0 (lhs := 20) (rhs := 19) (dst := 5) (by decide +kernel)
    (inst218 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h.limit h.cursor rfl
  let u1 := regStep l.actualEntry 218 s 5 (a.b.limit - a.b.atByte n)
  change At (a := a) l u1 222 at p1
  have a1 : Active l a u1 222 n := a0.regNext p1 (by decide)
  have val1 : HasWord u1 5 (a.b.limit - a.b.atByte n) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_addi e p1 (src := 0) (dst := 6) (by decide +kernel)
    (inst222 u1 (e.controls _ p1.frame).2.1)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 24 rfl
  let u2 := regStep l.actualEntry 222 u1 6 (24)
  change At (a := a) l u2 224 at p2
  have a2 : Active l a u2 224 n := a1.regNext p2 (by decide)
  have val2 : HasWord u2 6 (24) := word_set (validReg _ (by decide)) _
  have left : HasWord u2 5 (a.b.limit - a.b.atByte n) := val1.regKeep (by decide)
  have branch := one_bltu e p2 (lhs := 5) (rhs := 6) (target := 970) (by decide +kernel)
    (inst224 u2 (e.controls _ p2.frame).2.2) 746 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) left val2 rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have head : Path engine .linuxRV a.b
      [⟨address l.actualEntry 218,fetchWidth (address l.actualEntry 218) 218,[]⟩,
       ⟨address l.actualEntry 222,fetchWidth (address l.actualEntry 222) 222,[]⟩] s u2 := by
    exact r0.path.append (r1.path)
  have test : decide ((a.b.limit - a.b.atByte n).toNat < (24 : Address).toNat) =
      decide (1184 - (a.b.start + n) < 24) := by rw [roomNat fit];rfl
  simp only [test] at branch
  rw [roomCloseLog,e.located.entry]
  by_cases take : 1184 - (a.b.start + n) < 24
  · simp only [decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.jumpNext branch.2⟩
  · simp only [decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.skipNext branch.2⟩

end Quic.FramesOut.RISCV64
