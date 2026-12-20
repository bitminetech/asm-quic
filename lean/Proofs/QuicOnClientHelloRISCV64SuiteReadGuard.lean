import Proofs.QuicOnClientHelloRISCV64SuiteTest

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

def suiteReadGuardLog (b : Buffers) : List Event :=
  [⟨address b.entry 228,fetchWidth (address b.entry 228) 228,[]⟩,
   ⟨address b.entry 230,fetchWidth (address b.entry 230) 230,[]⟩,
   ⟨address b.entry 234,fetchWidth (address b.entry 234) 234,[]⟩,
   ⟨address b.entry 238,fetchWidth (address b.entry 238) 238,[]⟩,
   ⟨address b.entry 240,fetchWidth (address b.entry 240) 240,[]⟩]

theorem suiteReadGuardScope (e : Loaded l a) : Scoped .linuxRV a.b (suiteReadGuardLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 228)
    (by change 228 + _ ≤ 1482;have := (fw 228).2;omega) (fw 228).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 230)
    (by change 230 + _ ≤ 1482;have := (fw 230).2;omega) (fw 230).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 234)
    (by change 234 + _ ≤ 1482;have := (fw 234).2;omega) (fw 234).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 238)
    (by change 238 + _ ≤ 1482;have := (fw 238).2;omega) (fw 238).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 240)
    (by change 240 + _ ≤ 1482;have := (fw 240).2;omega) (fw 240).1 noAccess) ?_
  exact .empty

open Quic.TPRead (Wire)

theorem suiteReadGuard (e : Loaded l a) (c : Children RAMMachine) {cur last mask : Address} {xs ys : Wire}
    (h : SuiteAt l a s cur last xs ys mask 228) :
    ∃ t, Route engine .linuxRV a.b c ((suiteReadGuardLog a.b).map Observation.step) s t ∧
      SuiteAt l a t cur last xs ys mask (if xs.length < 2 then 1412 else 244) ∧ HasWord t 13 2 := by
  have len := h.window.remaining
  have ordered : cur.toNat ≤ last.toNat := by
    have := h.window.extent
    omega
  obtain ⟨mv,p0⟩ := one_add e h.exit.pc (lhs := 0) (rhs := 23) (dst := 11) (by decide +kernel)
    (inst228 s (e.controls _ h.exit.pc.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl
    h.savedEnd rfl
  rw [show (0 : Address) + last = last by simp] at mv p0
  let i := regStep l.actualEntry 228 s 11 last
  change At (a := a) l i 230 at p0
  have stop : HasWord i 11 last := word_set (validReg _ (by decide)) _
  have start : HasWord i 10 cur := h.cursor.regKeep (by decide)
  have branch := one_bltu e p0 (lhs := 11) (rhs := 10) (target := 1412)
    (by decide +kernel) (inst230 i (e.controls _ p0.frame).2.2) 1182 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) stop start rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [decide_eq_true_eq,if_neg (Nat.not_lt.mpr ordered)] at branch
  let u := skipStep l.actualEntry 230 i
  have p1 : At (a := a) l u 234 := branch.2
  obtain ⟨r1,p2⟩ := one_sub e p1 (lhs := 11) (rhs := 10) (dst := 12)
    (by decide +kernel) (inst234 u (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ stop.skip start.skip rfl
  let v := regStep l.actualEntry 234 u 12 (last-cur)
  change At (a := a) l v 238 at p2
  obtain ⟨r2,p3⟩ := one_reg e p2 (n := 13) (by decide +kernel)
    (inst238 v (e.controls _ p2.frame).2.1) (validReg _ (by decide)) 2
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let w := regStep l.actualEntry 238 v 13 2
  change At (a := a) l w 240 at p3
  have count : HasWord v 12 (last-cur) := word_set (validReg _ (by decide)) _
  have cmp := one_bltu e p3 (lhs := 12) (rhs := 13) (target := 1412)
    (by decide +kernel) (inst240 w (e.controls _ p3.frame).2.2) 1172 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (count.regKeep (by decide))
    (word_set (validReg _ (by decide)) _) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 228) 228 s,observe (address l.actualEntry 230) 230 i,observe (address l.actualEntry 234) 234 u,
      observe (address l.actualEntry 238) 238 v,observe (address l.actualEntry 240) 240 w] =
      suiteReadGuardLog a.b := by rw [← e.located.entry];rfl
  have path := mv.path.append (branch.1.path.append (r1.path.append (r2.path.append cmp.1.path)))
  change Path engine .linuxRV a.b [_,_,_,_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (suiteReadGuardScope e)
  rw [len,show (2 : Address).toNat = 2 by rfl] at cmp run
  have w2 : HasWord w 2 (a.b.fp .linuxRV) :=
    ((h.exit.sp.regKeep (by decide)).skip.regKeep (by decide)).regKeep (by decide)
  have w9 : HasWord w 9 a.b.connection :=
    ((h.conn.regKeep (by decide)).skip.regKeep (by decide)).regKeep (by decide)
  have w10 : HasWord w 10 cur :=
    (start.skip.regKeep (by decide)).regKeep (by decide)
  have w11 : HasWord w 11 last :=
    (stop.skip.regKeep (by decide)).regKeep (by decide)
  have w26 : HasWord w 26 a.b.work :=
    ((h.work.regKeep (by decide)).skip.regKeep (by decide)).regKeep (by decide)
  have w20 : HasWord w 20 a.b.stop :=
    ((h.limit.regKeep (by decide)).skip.regKeep (by decide)).regKeep (by decide)
  have w18 : HasWord w 18 a.b.tls :=
    ((h.tls.regKeep (by decide)).skip.regKeep (by decide)).regKeep (by decide)
  have w25 : HasWord w 25 a.b.stateBase :=
    ((h.base.regKeep (by decide)).skip.regKeep (by decide)).regKeep (by decide)
  have w22 : HasWord w 22 0 :=
    ((h.key.regKeep (by decide)).skip.regKeep (by decide)).regKeep (by decide)
  have w24 : HasWord w 24 0 :=
    ((h.group.regKeep (by decide)).skip.regKeep (by decide)).regKeep (by decide)
  have w21 : HasWord w 21 mask :=
    ((h.flags.regKeep (by decide)).skip.regKeep (by decide)).regKeep (by decide)
  have w19 : HasWord w 19 last :=
    ((h.bound.regKeep (by decide)).skip.regKeep (by decide)).regKeep (by decide)
  have w23 : HasWord w 23 last :=
    ((h.savedEnd.regKeep (by decide)).skip.regKeep (by decide)).regKeep (by decide)
  have w13 : HasWord w 13 2 := word_set (validReg _ (by decide)) _
  by_cases short : xs.length < 2
  · simp only [decide_eq_true_eq,if_pos short] at cmp run ⊢
    exact ⟨_,run,⟨⟨cmp.2,w2.jump,h.exit.bank⟩,h.outside,h.window,
      w9.jump,w20.jump,w26.jump,w18.jump,w25.jump,w22.jump,w24.jump,w21.jump,w10.jump,w19.jump,w23.jump⟩,w13.jump⟩
  · simp only [decide_eq_true_eq,if_neg short] at cmp run ⊢
    exact ⟨_,run,⟨⟨cmp.2,w2.skip,h.exit.bank⟩,h.outside,h.window,
      w9.skip,w20.skip,w26.skip,w18.skip,w25.skip,w22.skip,w24.skip,w21.skip,w10.skip,w19.skip,w23.skip⟩,w13.skip⟩

end Quic.OnClientHello.RISCV64
