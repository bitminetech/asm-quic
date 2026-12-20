import Proofs.QuicOnClientHelloRISCV64Mismatch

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

def randomLog (b : Buffers) : List Event :=
  [⟨address b.entry 98,fetchWidth (address b.entry 98) 98,[]⟩,
   ⟨address b.entry 102,fetchWidth (address b.entry 102) 102,[]⟩,
   ⟨address b.entry 106,fetchWidth (address b.entry 106) 106,[]⟩]

theorem randomScope (e : Loaded l a) : Scoped .linuxRV a.b (randomLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 98)
    (by change 98 + _ ≤ 1482;have := (fw 98).2;omega) (fw 98).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 102)
    (by change 102 + _ ≤ 1482;have := (fw 102).2;omega) (fw 102).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 106)
    (by change 106 + _ ≤ 1482;have := (fw 106).2;omega) (fw 106).1 noAccess) ?_
  exact .empty

open Quic.TPRead (Wire)

theorem checkRandom (e : Loaded l a) (c : Children RAMMachine) {xs : Wire}
    (h : LegacyAt l a s xs 98) :
    ∃ t, Route engine .linuxRV a.b c ((randomLog a.b).map Observation.step) s t ∧
      LegacyAt l a t xs (if xs.length < 32 then 1412 else 110) := by
  have p0 := h.exit.pc
  obtain ⟨r0,p1⟩ := one_sub e p0 (lhs := 20) (rhs := 10) (dst := 5)
    (by decide +kernel) (inst98 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h.limit h.next rfl
  let u := regStep l.actualEntry 98 s 5 (a.b.stop-(a.b.start+2))
  change At (a := a) l u 102 at p1
  have diff : HasWord u 5 (a.b.stop-(a.b.start+2)) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_reg e p1 (n := 6) (by decide +kernel)
    (inst102 u (e.controls _ p1.frame).2.2) (validReg _ (by decide)) 32
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let v := regStep l.actualEntry 102 u 6 32
  change At (a := a) l v 106 at p2
  have count : HasWord v 6 32 := word_set (validReg _ (by decide)) _
  have cmp := one_bltu e p2 (lhs := 5) (rhs := 6) (target := 1412)
    (by decide +kernel) (inst106 v (e.controls _ p2.frame).2.2) 1306 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    (diff.regKeep (by decide)) count rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 98) 98 s,observe (address l.actualEntry 102) 102 u,
      observe (address l.actualEntry 106) 106 v] = randomLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append (r1.path.append cmp.1.path)
  change Path engine .linuxRV a.b [_,_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (randomScope e)
  have w2 : HasWord v 2 (a.b.fp .linuxRV) := (h.exit.sp.regKeep (by decide)).regKeep (by decide)
  have w9 : HasWord v 9 a.b.connection := (h.conn.regKeep (by decide)).regKeep (by decide)
  have w20 : HasWord v 20 a.b.stop := (h.limit.regKeep (by decide)).regKeep (by decide)
  have w26 : HasWord v 26 a.b.work := (h.work.regKeep (by decide)).regKeep (by decide)
  have w18 : HasWord v 18 a.b.tls := (h.tls.regKeep (by decide)).regKeep (by decide)
  have w25 : HasWord v 25 a.b.stateBase := (h.base.regKeep (by decide)).regKeep (by decide)
  have w22 : HasWord v 22 0 := (h.key.regKeep (by decide)).regKeep (by decide)
  have w24 : HasWord v 24 0 := (h.group.regKeep (by decide)).regKeep (by decide)
  have w21 : HasWord v 21 0 := (h.flags.regKeep (by decide)).regKeep (by decide)
  have w10 : HasWord v 10 (a.b.start+2) := (h.next.regKeep (by decide)).regKeep (by decide)
  rw [h.tail.remaining,show (32 : Address).toNat = 32 by rfl] at cmp run
  by_cases small : xs.length < 32
  · simp only [decide_eq_true_eq,if_pos small] at cmp run ⊢
    exact ⟨_,run,⟨cmp.2,w2.jump,h.exit.bank⟩,h.outside,h.tail,
      w9.jump,w20.jump,w26.jump,w18.jump,w25.jump,w22.jump,w24.jump,w21.jump,w10.jump⟩
  · simp only [decide_eq_true_eq,if_neg small] at cmp run ⊢
    exact ⟨_,run,⟨cmp.2,w2.skip,h.exit.bank⟩,h.outside,h.tail,
      w9.skip,w20.skip,w26.skip,w18.skip,w25.skip,w22.skip,w24.skip,w21.skip,w10.skip⟩

end Quic.OnClientHello.RISCV64
