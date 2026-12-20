import Proofs.QuicOnClientHelloRISCV64PrefixByte

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
open Quic.OnEE (word_read)

variable {cur mask : Address} {xs : Wire}

def methodsLog (b : Buffers) : List Event :=
  [⟨address b.entry 300,fetchWidth (address b.entry 300) 300,[]⟩,
   ⟨address b.entry 302,fetchWidth (address b.entry 302) 302,[]⟩,
   ⟨address b.entry 304,fetchWidth (address b.entry 304) 304,[]⟩]

theorem methodsScope (e : Loaded l a) : Scoped .linuxRV a.b (methodsLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 300)
    (by change 300 + _ ≤ 1482;have := (fw 300).2;omega) (fw 300).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 302)
    (by change 302 + _ ≤ 1482;have := (fw 302).2;omega) (fw 302).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 304)
    (by change 304 + _ ≤ 1482;have := (fw 304).2;omega) (fw 304).1 noAccess) ?_
  exact .empty

theorem guardMethods (e : Loaded l a) (c : Children RAMMachine)
    (h : SuiteAt l a s cur cur [] xs mask 300) :
    ∃ t, Route engine .linuxRV a.b c ((methodsLog a.b).map Observation.step) s t ∧
      PrefixAt l a t cur mask xs (if xs = [] then 1412 else 308) := by
  have tail := h.window.empty
  have p0 := h.exit.pc
  obtain ⟨r0,p1⟩ := one_add e p0 (lhs := 0) (rhs := 19) (dst := 10) (by decide +kernel)
    (inst300 s (e.controls _ p0.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl h.bound rfl
  rw [show (0 : Address) + cur = cur by simp] at r0 p1
  let u := regStep l.actualEntry 300 s 10 cur
  change At (a := a) l u 302 at p1
  have next : HasWord u 10 cur := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_add e p1 (lhs := 0) (rhs := 20) (dst := 11) (by decide +kernel)
    (inst302 u (e.controls _ p1.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl
    (h.limit.regKeep (by decide)) rfl
  rw [show (0 : Address) + a.b.stop = a.b.stop by simp] at r1 p2
  let v := regStep l.actualEntry 302 u 11 a.b.stop
  change At (a := a) l v 304 at p2
  have stop : HasWord v 11 a.b.stop := word_set (validReg _ (by decide)) _
  have w10 : HasWord v 10 cur := next.regKeep (by decide)
  have cmp := one_branch e p2 (lhs := 10) (rhs := 11) (target := 1412)
    (by decide +kernel) (inst304 v (e.controls _ p2.frame).2.2) .ge 1108 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) w10 stop rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 300) 300 s,observe (address l.actualEntry 302) 302 u,
      observe (address l.actualEntry 304) 304 v] = methodsLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append (r1.path.append cmp.1.path)
  change Path engine .linuxRV a.b [_,_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (methodsScope e)
  have w2 : HasWord v 2 (a.b.fp .linuxRV) := (h.exit.sp.regKeep (by decide)).regKeep (by decide)
  have w9 : HasWord v 9 a.b.connection := (h.conn.regKeep (by decide)).regKeep (by decide)
  have w20 : HasWord v 20 a.b.stop := (h.limit.regKeep (by decide)).regKeep (by decide)
  have w26 : HasWord v 26 a.b.work := (h.work.regKeep (by decide)).regKeep (by decide)
  have w18 : HasWord v 18 a.b.tls := (h.tls.regKeep (by decide)).regKeep (by decide)
  have w25 : HasWord v 25 a.b.stateBase := (h.base.regKeep (by decide)).regKeep (by decide)
  have w22 : HasWord v 22 0 := (h.key.regKeep (by decide)).regKeep (by decide)
  have w24 : HasWord v 24 0 := (h.group.regKeep (by decide)).regKeep (by decide)
  have w21 : HasWord v 21 mask := (h.flags.regKeep (by decide)).regKeep (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,tail.atEnd] at cmp run
  by_cases done : xs = []
  · simp only [if_pos done] at cmp run ⊢
    exact ⟨_,run,⟨cmp.2,w2.jump,h.exit.bank⟩,h.outside,tail,
      w9.jump,w20.jump,w26.jump,w18.jump,w25.jump,w22.jump,w24.jump,w21.jump,w10.jump⟩
  · simp only [if_neg done] at cmp run ⊢
    exact ⟨_,run,⟨cmp.2,w2.skip,h.exit.bank⟩,h.outside,tail,
      w9.skip,w20.skip,w26.skip,w18.skip,w25.skip,w22.skip,w24.skip,w21.skip,w10.skip⟩


def methodLog (b : Buffers) : List Event :=
  [⟨address b.entry 348,fetchWidth (address b.entry 348) 348,[]⟩,
   ⟨address b.entry 350,fetchWidth (address b.entry 350) 350,[]⟩]

theorem methodScope (e : Loaded l a) : Scoped .linuxRV a.b (methodLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 348)
    (by change 348 + _ ≤ 1482;have := (fw 348).2;omega) (fw 348).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 350)
    (by change 350 + _ ≤ 1482;have := (fw 350).2;omega) (fw 350).1 noAccess) ?_
  exact .empty

theorem guardMethod (e : Loaded l a) (c : Children RAMMachine)
    (h : PrefixAt l a s cur mask xs 348) :
    ∃ t, Route engine .linuxRV a.b c ((methodLog a.b).map Observation.step) s t ∧
      PrefixAt l a t cur mask xs (if xs = [] then 1412 else 354) := by
  have tail := h.tail
  have p0 := h.exit.pc
  obtain ⟨r1,p2⟩ := one_add e p0 (lhs := 0) (rhs := 20) (dst := 11) (by decide +kernel)
    (inst348 s (e.controls _ p0.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl
    h.limit rfl
  rw [show (0 : Address) + a.b.stop = a.b.stop by simp] at r1 p2
  let v := regStep l.actualEntry 348 s 11 a.b.stop
  change At (a := a) l v 350 at p2
  have stop : HasWord v 11 a.b.stop := word_set (validReg _ (by decide)) _
  have w10 : HasWord v 10 cur := h.next.regKeep (by decide)
  have cmp := one_branch e p2 (lhs := 10) (rhs := 11) (target := 1412)
    (by decide +kernel) (inst350 v (e.controls _ p2.frame).2.2) .ge 1062 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) w10 stop rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 348) 348 s,
      observe (address l.actualEntry 350) 350 v] = methodLog a.b := by rw [← e.located.entry];rfl
  have path := r1.path.append cmp.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (methodScope e)
  have w2 : HasWord v 2 (a.b.fp .linuxRV) := h.exit.sp.regKeep (by decide)
  have w9 : HasWord v 9 a.b.connection := h.conn.regKeep (by decide)
  have w20 : HasWord v 20 a.b.stop := h.limit.regKeep (by decide)
  have w26 : HasWord v 26 a.b.work := h.work.regKeep (by decide)
  have w18 : HasWord v 18 a.b.tls := h.tls.regKeep (by decide)
  have w25 : HasWord v 25 a.b.stateBase := h.base.regKeep (by decide)
  have w22 : HasWord v 22 0 := h.key.regKeep (by decide)
  have w24 : HasWord v 24 0 := h.group.regKeep (by decide)
  have w21 : HasWord v 21 mask := h.flags.regKeep (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,tail.atEnd] at cmp run
  by_cases done : xs = []
  · simp only [if_pos done] at cmp run ⊢
    exact ⟨_,run,⟨cmp.2,w2.jump,h.exit.bank⟩,h.outside,tail,
      w9.jump,w20.jump,w26.jump,w18.jump,w25.jump,w22.jump,w24.jump,w21.jump,w10.jump⟩
  · simp only [if_neg done] at cmp run ⊢
    exact ⟨_,run,⟨cmp.2,w2.skip,h.exit.bank⟩,h.outside,tail,
      w9.skip,w20.skip,w26.skip,w18.skip,w25.skip,w22.skip,w24.skip,w21.skip,w10.skip⟩

end Quic.OnClientHello.RISCV64
