import Proofs.QuicFramesOutRISCV64PingSites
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

def pingSpaceLog (b : Buffers) : List Event :=
  [⟨address b.entry 878,fetchWidth (address b.entry 878) 878,[]⟩,
   ⟨address b.entry 880,fetchWidth (address b.entry 880) 880,[]⟩]

theorem pingSpaceScope (e : Loaded l a) : Scoped .linuxRV a.b (pingSpaceLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 878)
    (by change 878 + _ ≤ 1012;have := (fw 878).2;omega) (fw 878).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 880)
    (by change 880 + _ ≤ 1012;have := (fw 880).2;omega) (fw 880).1 noAccess) ?_
  exact .empty

theorem pingSpace (e : Loaded l a) (h : Active l a s 878 n) :
    ∃ t, Path engine .linuxRV a.b (pingSpaceLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if a.b.space ≠ 2 then 970 else 884) n := by
  have eq : BitVec.ofNat 64 a.b.space = 2 ↔ a.b.space = 2 := by
    have small := e.geometry.space
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  obtain ⟨lit,p1⟩ := one_addi e h.atSite (src := 0) (dst := 6) (by decide +kernel)
    (inst878 s (e.controls _ h.atSite.frame).2.1)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 2 rfl
  let u := regStep l.actualEntry 878 s 6 2
  change At (a := a) l u 880 at p1
  have hu : Active l a u 880 n := h.regNext p1 (by decide)
  have testVal : HasWord u 6 2 := word_set (validReg _ (by decide)) _
  have branch := one_branch e p1 (lhs := 18) (rhs := 6) (target := 970) (by decide +kernel)
    (inst880 u (e.controls _ p1.frame).2.2) .ne 90 _ 2 (.inr (validReg _ (by decide)))
    (.inr (validReg _ (by decide))) hu.space testVal rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,ne_eq,eq] at branch
  rw [pingSpaceLog,e.located.entry]
  by_cases take : a.b.space ≠ 2
  · simp [take] at branch ⊢
    exact ⟨_,lit.path.append branch.1.path,rfl,hu.jumpNext branch.2⟩
  · simp [take] at branch ⊢
    exact ⟨_,lit.path.append branch.1.path,rfl,hu.skipNext branch.2⟩

def applicationSpaceLog (b : Buffers) : List Event :=
  [⟨address b.entry 794,fetchWidth (address b.entry 794) 794,[]⟩,
   ⟨address b.entry 796,fetchWidth (address b.entry 796) 796,[]⟩]

theorem applicationSpaceScope (e : Loaded l a) : Scoped .linuxRV a.b (applicationSpaceLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 794)
    (by change 794 + _ ≤ 1012;have := (fw 794).2;omega) (fw 794).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 796)
    (by change 796 + _ ≤ 1012;have := (fw 796).2;omega) (fw 796).1 noAccess) ?_
  exact .empty

theorem applicationSpace (e : Loaded l a) (h : Active l a s 794 n) :
    ∃ t, Path engine .linuxRV a.b (applicationSpaceLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if a.b.space ≠ 2 then 854 else 800) n := by
  have eq : BitVec.ofNat 64 a.b.space = 2 ↔ a.b.space = 2 := by
    have small := e.geometry.space
    rw [← BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
    rfl
  obtain ⟨lit,p1⟩ := one_addi e h.atSite (src := 0) (dst := 5) (by decide +kernel)
    (inst794 s (e.controls _ h.atSite.frame).2.1)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 2 rfl
  let u := regStep l.actualEntry 794 s 5 2
  change At (a := a) l u 796 at p1
  have hu : Active l a u 796 n := h.regNext p1 (by decide)
  have testVal : HasWord u 5 2 := word_set (validReg _ (by decide)) _
  have branch := one_branch e p1 (lhs := 18) (rhs := 5) (target := 854) (by decide +kernel)
    (inst796 u (e.controls _ p1.frame).2.2) .ne 58 _ 2 (.inr (validReg _ (by decide)))
    (.inr (validReg _ (by decide))) hu.space testVal rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,ne_eq,eq] at branch
  rw [applicationSpaceLog,e.located.entry]
  by_cases take : a.b.space ≠ 2
  · simp [take] at branch ⊢
    exact ⟨_,lit.path.append branch.1.path,rfl,hu.jumpNext branch.2⟩
  · simp [take] at branch ⊢
    exact ⟨_,lit.path.append branch.1.path,rfl,hu.skipNext branch.2⟩

def probeTestLog (b : Buffers) : List Event :=
  [⟨address b.entry 866,fetchWidth (address b.entry 866) 866,[(.read,b.sprec,8)]⟩,
   ⟨address b.entry 870,fetchWidth (address b.entry 870) 870,[]⟩,
   ⟨address b.entry 874,fetchWidth (address b.entry 874) 874,[]⟩]

theorem probeTestScope (e : Loaded l a) : Scoped .linuxRV a.b (probeTestLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 866)
    (by change 866 + _ ≤ 1012;have := (fw 866).2;omega) (fw 866).1 (singleAccess
      (x := (.read,a.b.sprec,8)) (show reads .linuxRV a.b (a.b.sprec) 8 from .inl (ackRange g).1))) ?_
  refine Scoped.cons (g.observed (d := 870)
    (by change 870 + _ ≤ 1012;have := (fw 870).2;omega) (fw 870).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 874)
    (by change 874 + _ ≤ 1012;have := (fw 874).2;omega) (fw 874).1 noAccess) ?_
  exact .empty

theorem probeTest (e : Loaded l a) (h : Active l a s 866 n) {flags : Address}
    (data : mappedBytes (mapping a s) a.b.sprec 8 = flags) :
    ∃ t, Path engine .linuxRV a.b (probeTestLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if flags &&& 8 ≠ 0 then 898 else 878) n := by
  have p0 := h.atSite
  have a0 := h
  have ok : canRead a.b (a.b.sprec) 8 :=
    ⟨by decide,(ackRange e.geometry).2,.inl (ackRange e.geometry).1⟩
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 24) (dst := 5) (by decide +kernel)
    (inst866 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.sprec 0 rfl a.b.sprec (BitVec.add_zero _) ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [data] at r0 p1
  let u1 := regStep l.actualEntry 866 s 5 (flags)
  change At (a := a) l u1 870 at p1
  have a1 : Active l a u1 870 n := a0.regNext p1 (by decide)
  have val1 : HasWord u1 5 (flags) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_andi e p1 (src := 5) (dst := 5) (by decide +kernel)
    (inst870 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ val1 8 rfl
  let u2 := regStep l.actualEntry 870 u1 5 (flags &&& 8)
  change At (a := a) l u2 874 at p2
  have a2 : Active l a u2 874 n := a1.regNext p2 (by decide)
  have val2 : HasWord u2 5 (flags &&& 8) := word_set (validReg _ (by decide)) _
  have branch := one_branch e p2 (lhs := 5) (rhs := 0) (target := 898) (by decide +kernel)
    (inst874 u2 (e.controls _ p2.frame).2.2) .ne 24 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) val2 rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have head : Path engine .linuxRV a.b
      [⟨address l.actualEntry 866,fetchWidth (address l.actualEntry 866) 866,[(.read,a.b.sprec,8)]⟩,
       ⟨address l.actualEntry 870,fetchWidth (address l.actualEntry 870) 870,[]⟩] s u2 := by
    have first := r0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 866,fetchWidth (address l.actualEntry 866) 866,
      [(.read,reg s .x24,8)]⟩] s u1 at first
    have base : reg s .x24 = a.b.sprec := by
      have start : s.regs.get? .x24 = some a.b.sprec := h.sprec
      simp [reg,start]
    rw [base] at first
    exact first.append (r1.path)
  have test : Condition.ne.holds (flags &&& 8) 0 =
      decide (flags &&& 8 ≠ 0) := by
    simp [Condition.holds,ne_eq]
  simp only [test] at branch
  rw [probeTestLog,e.located.entry]
  by_cases take : flags &&& 8 ≠ 0
  · simp only [decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.jumpNext branch.2⟩
  · simp only [decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.skipNext branch.2⟩

def elicitingTestLog (b : Buffers) : List Event :=
  [⟨address b.entry 854,fetchWidth (address b.entry 854) 854,[(.read,b.packet+40,8)]⟩,
   ⟨address b.entry 858,fetchWidth (address b.entry 858) 858,[]⟩,
   ⟨address b.entry 862,fetchWidth (address b.entry 862) 862,[]⟩]

theorem elicitingTestScope (e : Loaded l a) : Scoped .linuxRV a.b (elicitingTestLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 854)
    (by change 854 + _ ≤ 1012;have := (fw 854).2;omega) (fw 854).1 (singleAccess
      (x := (.read,a.b.packet+40,8)) (show reads .linuxRV a.b (a.b.packet+40) 8 from .inr (.inr (.inl g.packetFlagsRange))))) ?_
  refine Scoped.cons (g.observed (d := 858)
    (by change 858 + _ ≤ 1012;have := (fw 858).2;omega) (fw 858).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 862)
    (by change 862 + _ ≤ 1012;have := (fw 862).2;omega) (fw 862).1 noAccess) ?_
  exact .empty

theorem elicitingTest (e : Loaded l a) (h : Active l a s 854 n) {flags : Address}
    (data : mappedBytes (mapping a s) (a.b.packet+40) 8 = flags) :
    ∃ t, Path engine .linuxRV a.b (elicitingTestLog a.b) s t ∧ t.mem = s.mem ∧
      Active l a t (if flags &&& 2 ≠ 0 then 958 else 866) n := by
  have p0 := h.atSite
  have a0 := h
  have ok : canRead a.b (a.b.packet+40) 8 :=
    ⟨by decide,e.geometry.flagAlign,.inr (.inr (.inl e.geometry.packetFlagsRange))⟩
  obtain ⟨r0,p1⟩ := one_load8 e p0 (src := 21) (dst := 5) (by decide +kernel)
    (inst854 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.packet 40 rfl (a.b.packet+40) rfl ok (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [data] at r0 p1
  let u1 := regStep l.actualEntry 854 s 5 (flags)
  change At (a := a) l u1 858 at p1
  have a1 : Active l a u1 858 n := a0.regNext p1 (by decide)
  have val1 : HasWord u1 5 (flags) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_andi e p1 (src := 5) (dst := 5) (by decide +kernel)
    (inst858 u1 (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ val1 2 rfl
  let u2 := regStep l.actualEntry 858 u1 5 (flags &&& 2)
  change At (a := a) l u2 862 at p2
  have a2 : Active l a u2 862 n := a1.regNext p2 (by decide)
  have val2 : HasWord u2 5 (flags &&& 2) := word_set (validReg _ (by decide)) _
  have branch := one_branch e p2 (lhs := 5) (rhs := 0) (target := 958) (by decide +kernel)
    (inst862 u2 (e.controls _ p2.frame).2.2) .ne 96 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) val2 rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have head : Path engine .linuxRV a.b
      [⟨address l.actualEntry 854,fetchWidth (address l.actualEntry 854) 854,[(.read,a.b.packet+40,8)]⟩,
       ⟨address l.actualEntry 858,fetchWidth (address l.actualEntry 858) 858,[]⟩] s u2 := by
    have first := r0.path
    change Path engine .linuxRV a.b [⟨address l.actualEntry 854,fetchWidth (address l.actualEntry 854) 854,
      [(.read,reg s .x21+40,8)]⟩] s u1 at first
    have base : reg s .x21 = a.b.packet := by
      have start : s.regs.get? .x21 = some a.b.packet := h.packet
      simp [reg,start]
    rw [base] at first
    exact first.append (r1.path)
  have test : Condition.ne.holds (flags &&& 2) 0 =
      decide (flags &&& 2 ≠ 0) := by
    simp [Condition.holds,ne_eq]
  simp only [test] at branch
  rw [elicitingTestLog,e.located.entry]
  by_cases take : flags &&& 2 ≠ 0
  · simp only [decide_eq_true_eq,if_pos take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.jumpNext branch.2⟩
  · simp only [decide_eq_true_eq,if_neg take] at branch ⊢
    exact ⟨_,head.append branch.1.path,rfl,a2.skipNext branch.2⟩

end Quic.FramesOut.RISCV64
