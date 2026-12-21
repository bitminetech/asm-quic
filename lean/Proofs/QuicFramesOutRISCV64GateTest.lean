import Proofs.QuicFramesOutRISCV64GateTestSites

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

variable {n : Nat}

open Quic.StreamFree.Registered (wordAt)

def cryptoGateTestLog (b : Buffers) : List Event :=
  [⟨address b.entry 506,fetchWidth (address b.entry 506) 506,[(.read,cell .linuxRV b 200,8)]⟩,
   ⟨address b.entry 508,fetchWidth (address b.entry 508) 508,[]⟩]

theorem cryptoGateTestScope (e : Loaded l a) : Scoped .linuxRV a.b (cryptoGateTestLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 506)
    (by change 506 + _ ≤ 1012;have := (fw 506).2;omega) (fw 506).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 200,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack _ _) (g.frameWord (off := 200) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 508)
    (by change 508 + _ ≤ 1012;have := (fw 508).2;omega) (fw 508).1 noAccess) ?_
  exact .empty


theorem cryptoGateTest (e : Loaded l a) (h : Active l a s 506 n) {v : Address}
    (answer : wordAt (bytes a s) (localPtr .linuxRV a.b 56) = v) :
    ∃ t, Path engine .linuxRV a.b (cryptoGateTestLog a.b) s t ∧ t.mem = s.mem ∧ HasWord t 10 v ∧
      Active l a t (if v = 0 then 794 else 512) n := by
  have g := e.geometry
  have addr : localPtr .linuxRV a.b 56 = cell .linuxRV a.b 200 := by rfl
  have ok : canRead a.b (cell .linuxRV a.b 200) 8 :=
    ⟨by decide,g.cellAlign (d := 200) (by decide) (by decide),
      .inr (.inr (.inr (subinside (Geometry.scratchStack _ _)
        (g.frameWord (off := 200) (by decide) (by decide)))))⟩
  have value : mappedBytes (mapping a s) (cell .linuxRV a.b 200) 8 = v :=
    (mappedWord (a := a) (s := s) (subvalid g.stack (g.gateLocalInside (off := 56) (by decide) (by decide))) rfl).trans answer
  obtain ⟨r,p⟩ := one_load8 e h.atSite (src := 2) (dst := 10) (by decide +kernel)
    (inst506 s (e.controls _ h.atSite.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.sp 200 rfl (cell .linuxRV a.b 200) rfl ok
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [value] at r p
  let u := regStep l.actualEntry 506 s 10 v
  change At (a := a) l u 508 at p
  have start := h.regNext p (by decide)
  have path := r.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 506,fetchWidth (address l.actualEntry 506) 506,
    [(.read,reg s .x2+200,8)]⟩] s u at path
  rw [reg2 h.sp] at path
  have run := one_branch e p (lhs := 10) (rhs := 0) (target := 794) (by decide +kernel)
    (inst508 u (e.controls _ p.frame).2.2) .eq 286 v 0
    (.inr (validReg _ (by decide))) (.inl rfl) (word_set (validReg _ (by decide)) _) rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds] at run
  rw [cryptoGateTestLog,e.located.entry]
  by_cases z : v = 0
  · simp only [decide_eq_true_eq,if_pos z] at run ⊢
    exact ⟨_,path.append run.1.path,rfl,HasWord.jump (word_set (validReg _ (by decide)) _),start.jumpNext run.2⟩
  · simp only [decide_eq_true_eq,if_neg z] at run ⊢
    exact ⟨_,path.append run.1.path,rfl,HasWord.skip (word_set (validReg _ (by decide)) _),start.skipNext run.2⟩

def pingGateTestLog (b : Buffers) : List Event :=
  [⟨address b.entry 922,fetchWidth (address b.entry 922) 922,[(.read,cell .linuxRV b 200,8)]⟩,
   ⟨address b.entry 924,fetchWidth (address b.entry 924) 924,[]⟩]

theorem pingGateTestScope (e : Loaded l a) : Scoped .linuxRV a.b (pingGateTestLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 922)
    (by change 922 + _ ≤ 1012;have := (fw 922).2;omega) (fw 922).1 (singleAccess
      (x := (.read,cell .linuxRV a.b 200,8)) (.inr (.inr (.inr (subinside (Geometry.scratchStack _ _) (g.frameWord (off := 200) (by decide) (by decide)))))))) ?_
  refine Scoped.cons (g.observed (d := 924)
    (by change 924 + _ ≤ 1012;have := (fw 924).2;omega) (fw 924).1 noAccess) ?_
  exact .empty


theorem pingGateTest (e : Loaded l a) (h : Active l a s 922 n) {v : Address}
    (answer : wordAt (bytes a s) (localPtr .linuxRV a.b 56) = v) :
    ∃ t, Path engine .linuxRV a.b (pingGateTestLog a.b) s t ∧ t.mem = s.mem ∧ HasWord t 10 v ∧
      Active l a t (if v = 0 then 970 else 926) n := by
  have g := e.geometry
  have addr : localPtr .linuxRV a.b 56 = cell .linuxRV a.b 200 := by rfl
  have ok : canRead a.b (cell .linuxRV a.b 200) 8 :=
    ⟨by decide,g.cellAlign (d := 200) (by decide) (by decide),
      .inr (.inr (.inr (subinside (Geometry.scratchStack _ _)
        (g.frameWord (off := 200) (by decide) (by decide)))))⟩
  have value : mappedBytes (mapping a s) (cell .linuxRV a.b 200) 8 = v :=
    (mappedWord (a := a) (s := s) (subvalid g.stack (g.gateLocalInside (off := 56) (by decide) (by decide))) rfl).trans answer
  obtain ⟨r,p⟩ := one_load8 e h.atSite (src := 2) (dst := 10) (by decide +kernel)
    (inst922 s (e.controls _ h.atSite.frame).2.1)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ h.sp 200 rfl (cell .linuxRV a.b 200) rfl ok
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [value] at r p
  let u := regStep l.actualEntry 922 s 10 v
  change At (a := a) l u 924 at p
  have start := h.regNext p (by decide)
  have path := r.path
  change Path engine .linuxRV a.b [⟨address l.actualEntry 922,fetchWidth (address l.actualEntry 922) 922,
    [(.read,reg s .x2+200,8)]⟩] s u at path
  rw [reg2 h.sp] at path
  have run := one_branch e p (lhs := 10) (rhs := 0) (target := 970) (by decide +kernel)
    (inst924 u (e.controls _ p.frame).2.1) .eq 46 v 0
    (.inr (validReg _ (by decide))) (.inl rfl) (word_set (validReg _ (by decide)) _) rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds] at run
  rw [pingGateTestLog,e.located.entry]
  by_cases z : v = 0
  · simp only [decide_eq_true_eq,if_pos z] at run ⊢
    exact ⟨_,path.append run.1.path,rfl,HasWord.jump (word_set (validReg _ (by decide)) _),start.jumpNext run.2⟩
  · simp only [decide_eq_true_eq,if_neg z] at run ⊢
    exact ⟨_,path.append run.1.path,rfl,HasWord.skip (word_set (validReg _ (by decide)) _),start.skipNext run.2⟩

end Quic.FramesOut.RISCV64
