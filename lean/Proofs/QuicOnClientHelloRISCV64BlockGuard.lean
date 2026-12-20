import Proofs.QuicOnClientHelloRISCV64CompressionRun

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

def blockGuardLog (b : Buffers) : List Event :=
  [⟨address b.entry 392,fetchWidth (address b.entry 392) 392,[]⟩,
   ⟨address b.entry 394,fetchWidth (address b.entry 394) 394,[]⟩,
   ⟨address b.entry 398,fetchWidth (address b.entry 398) 398,[]⟩,
   ⟨address b.entry 402,fetchWidth (address b.entry 402) 402,[]⟩,
   ⟨address b.entry 404,fetchWidth (address b.entry 404) 404,[]⟩]

theorem blockGuardScope (e : Loaded l a) : Scoped .linuxRV a.b (blockGuardLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 392)
    (by change 392 + _ ≤ 1482;have := (fw 392).2;omega) (fw 392).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 394)
    (by change 394 + _ ≤ 1482;have := (fw 394).2;omega) (fw 394).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 398)
    (by change 398 + _ ≤ 1482;have := (fw 398).2;omega) (fw 398).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 402)
    (by change 402 + _ ≤ 1482;have := (fw 402).2;omega) (fw 402).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 404)
    (by change 404 + _ ≤ 1482;have := (fw 404).2;omega) (fw 404).1 noAccess) ?_
  exact .empty

open Quic.TPRead (Wire)

theorem blockGuard (e : Loaded l a) (c : Children RAMMachine) {cur mask : Address} {xs : Wire}
    (h : PrefixAt l a s cur mask xs 392) :
    ∃ t, Route engine .linuxRV a.b c ((blockGuardLog a.b).map Observation.step) s t ∧
      PrefixAt l a t cur mask xs (if xs.length < 2 then 1412 else 408) ∧ HasWord t 13 2 := by
  have len := h.tail.remaining
  have ordered : cur.toNat ≤ a.b.stop.toNat := by
    have := h.tail.last
    omega
  obtain ⟨mv,p0⟩ := one_add e h.exit.pc (lhs := 0) (rhs := 20) (dst := 11) (by decide +kernel)
    (inst392 s (e.controls _ h.exit.pc.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl
    h.limit rfl
  rw [show (0 : Address) + a.b.stop = a.b.stop by simp] at mv p0
  let i := regStep l.actualEntry 392 s 11 a.b.stop
  change At (a := a) l i 394 at p0
  have stop : HasWord i 11 a.b.stop := word_set (validReg _ (by decide)) _
  have start : HasWord i 10 cur := h.next.regKeep (by decide)
  have branch := one_bltu e p0 (lhs := 11) (rhs := 10) (target := 1412)
    (by decide +kernel) (inst394 i (e.controls _ p0.frame).2.2) 1018 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) stop start rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [decide_eq_true_eq,if_neg (Nat.not_lt.mpr ordered)] at branch
  let u := skipStep l.actualEntry 394 i
  have p1 : At (a := a) l u 398 := branch.2
  obtain ⟨r1,p2⟩ := one_sub e p1 (lhs := 11) (rhs := 10) (dst := 12)
    (by decide +kernel) (inst398 u (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ stop.skip start.skip rfl
  let v := regStep l.actualEntry 398 u 12 (a.b.stop-cur)
  change At (a := a) l v 402 at p2
  obtain ⟨r2,p3⟩ := one_reg e p2 (n := 13) (by decide +kernel)
    (inst402 v (e.controls _ p2.frame).2.1) (validReg _ (by decide)) 2
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let w := regStep l.actualEntry 402 v 13 2
  change At (a := a) l w 404 at p3
  have count : HasWord v 12 (a.b.stop-cur) := word_set (validReg _ (by decide)) _
  have cmp := one_bltu e p3 (lhs := 12) (rhs := 13) (target := 1412)
    (by decide +kernel) (inst404 w (e.controls _ p3.frame).2.2) 1008 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (count.regKeep (by decide))
    (word_set (validReg _ (by decide)) _) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 392) 392 s,observe (address l.actualEntry 394) 394 i,observe (address l.actualEntry 398) 398 u,
      observe (address l.actualEntry 402) 402 v,observe (address l.actualEntry 404) 404 w] =
      blockGuardLog a.b := by rw [← e.located.entry];rfl
  have path := mv.path.append (branch.1.path.append (r1.path.append (r2.path.append cmp.1.path)))
  change Path engine .linuxRV a.b [_,_,_,_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (blockGuardScope e)
  rw [len,show (2 : Address).toNat = 2 by rfl] at cmp run
  have w2 : HasWord w 2 (a.b.fp .linuxRV) :=
    ((h.exit.sp.regKeep (by decide)).skip.regKeep (by decide)).regKeep (by decide)
  have w9 : HasWord w 9 a.b.connection :=
    ((h.conn.regKeep (by decide)).skip.regKeep (by decide)).regKeep (by decide)
  have w10 : HasWord w 10 cur :=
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
  have w21 : HasWord w 21 mask :=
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
