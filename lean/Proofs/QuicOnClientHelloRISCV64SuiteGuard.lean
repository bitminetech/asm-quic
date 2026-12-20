import Proofs.QuicOnClientHelloRISCV64SessionReject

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

def suiteGuardLog (b : Buffers) : List Event :=
  [⟨address b.entry 158,fetchWidth (address b.entry 158) 158,[]⟩,
   ⟨address b.entry 160,fetchWidth (address b.entry 160) 160,[]⟩,
   ⟨address b.entry 164,fetchWidth (address b.entry 164) 164,[]⟩,
   ⟨address b.entry 168,fetchWidth (address b.entry 168) 168,[]⟩,
   ⟨address b.entry 170,fetchWidth (address b.entry 170) 170,[]⟩]

theorem suiteGuardScope (e : Loaded l a) : Scoped .linuxRV a.b (suiteGuardLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 158)
    (by change 158 + _ ≤ 1482;have := (fw 158).2;omega) (fw 158).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 160)
    (by change 160 + _ ≤ 1482;have := (fw 160).2;omega) (fw 160).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 164)
    (by change 164 + _ ≤ 1482;have := (fw 164).2;omega) (fw 164).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 168)
    (by change 168 + _ ≤ 1482;have := (fw 168).2;omega) (fw 168).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 170)
    (by change 170 + _ ≤ 1482;have := (fw 170).2;omega) (fw 170).1 noAccess) ?_
  exact .empty

open Quic.TPRead (Wire)

theorem suiteGuard (e : Loaded l a) (c : Children RAMMachine) {xs : Wire}
    (h : SessionLengthAt l a s xs 158) :
    ∃ t, Route engine .linuxRV a.b c ((suiteGuardLog a.b).map Observation.step) s t ∧
      SessionLengthAt l a t xs (if xs.length < 2 then 1412 else 174) ∧ HasWord t 13 2 := by
  have len := h.tail.remaining
  have ordered : (a.b.start+2+32+1).toNat ≤ a.b.stop.toNat := by
    have := h.tail.last
    omega
  obtain ⟨mv,p0⟩ := one_add e h.exit.pc (lhs := 0) (rhs := 20) (dst := 11) (by decide +kernel)
    (inst158 s (e.controls _ h.exit.pc.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl
    h.limit rfl
  rw [show (0 : Address) + a.b.stop = a.b.stop by simp] at mv p0
  let i := regStep l.actualEntry 158 s 11 a.b.stop
  change At (a := a) l i 160 at p0
  have stop : HasWord i 11 a.b.stop := word_set (validReg _ (by decide)) _
  have start : HasWord i 10 (a.b.start+2+32+1) := h.next.regKeep (by decide)
  have branch := one_bltu e p0 (lhs := 11) (rhs := 10) (target := 1412)
    (by decide +kernel) (inst160 i (e.controls _ p0.frame).2.2) 1252 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) stop start rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [decide_eq_true_eq,if_neg (Nat.not_lt.mpr ordered)] at branch
  let u := skipStep l.actualEntry 160 i
  have p1 : At (a := a) l u 164 := branch.2
  obtain ⟨r1,p2⟩ := one_sub e p1 (lhs := 11) (rhs := 10) (dst := 12)
    (by decide +kernel) (inst164 u (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ stop.skip start.skip rfl
  let v := regStep l.actualEntry 164 u 12 (a.b.stop-(a.b.start+2+32+1))
  change At (a := a) l v 168 at p2
  obtain ⟨r2,p3⟩ := one_reg e p2 (n := 13) (by decide +kernel)
    (inst168 v (e.controls _ p2.frame).2.1) (validReg _ (by decide)) 2
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let w := regStep l.actualEntry 168 v 13 2
  change At (a := a) l w 170 at p3
  have count : HasWord v 12 (a.b.stop-(a.b.start+2+32+1)) := word_set (validReg _ (by decide)) _
  have cmp := one_bltu e p3 (lhs := 12) (rhs := 13) (target := 1412)
    (by decide +kernel) (inst170 w (e.controls _ p3.frame).2.2) 1242 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (count.regKeep (by decide))
    (word_set (validReg _ (by decide)) _) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 158) 158 s,observe (address l.actualEntry 160) 160 i,observe (address l.actualEntry 164) 164 u,
      observe (address l.actualEntry 168) 168 v,observe (address l.actualEntry 170) 170 w] =
      suiteGuardLog a.b := by rw [← e.located.entry];rfl
  have path := mv.path.append (branch.1.path.append (r1.path.append (r2.path.append cmp.1.path)))
  change Path engine .linuxRV a.b [_,_,_,_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (suiteGuardScope e)
  rw [len,show (2 : Address).toNat = 2 by rfl] at cmp run
  have w2 : HasWord w 2 (a.b.fp .linuxRV) :=
    ((h.exit.sp.regKeep (by decide)).skip.regKeep (by decide)).regKeep (by decide)
  have w9 : HasWord w 9 a.b.connection :=
    ((h.conn.regKeep (by decide)).skip.regKeep (by decide)).regKeep (by decide)
  have w10 : HasWord w 10 (a.b.start+2+32+1) :=
    (start.skip.regKeep (by decide)).regKeep (by decide)
  have w11 : HasWord w 11 a.b.stop :=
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
  have w21 : HasWord w 21 0 :=
    ((h.flags.regKeep (by decide)).skip.regKeep (by decide)).regKeep (by decide)
  have w13 : HasWord w 13 2 := word_set (validReg _ (by decide)) _
  by_cases short : xs.length < 2
  · simp only [decide_eq_true_eq,if_pos short] at cmp run ⊢
    exact ⟨_,run,⟨⟨cmp.2,w2.jump,h.exit.bank⟩,h.outside,h.tail,
      w9.jump,w20.jump,w26.jump,w18.jump,w25.jump,w22.jump,w24.jump,w21.jump,w10.jump⟩,w13.jump⟩
  · simp only [decide_eq_true_eq,if_neg short] at cmp run ⊢
    exact ⟨_,run,⟨⟨cmp.2,w2.skip,h.exit.bank⟩,h.outside,h.tail,
      w9.skip,w20.skip,w26.skip,w18.skip,w25.skip,w22.skip,w24.skip,w21.skip,w10.skip⟩,w13.skip⟩

end Quic.OnClientHello.RISCV64
