import Proofs.QuicOnClientHelloRISCV64InnerBoundsSites

noncomputable section
namespace Quic.OnClientHello.RISCV64.Inner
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
variable {q : Offers} {mark cur last : Address} {xs ys : Wire}

def boundsLog (k : InnerField) (b : Buffers) : List Event :=
  [⟨address b.entry (guardOffset k + 0),fetchWidth (address b.entry (guardOffset k + 0)) (guardOffset k + 0),[]⟩,
   ⟨address b.entry (guardOffset k + 4),fetchWidth (address b.entry (guardOffset k + 4)) (guardOffset k + 4),[]⟩,
   ⟨address b.entry (guardOffset k + 8),fetchWidth (address b.entry (guardOffset k + 8)) (guardOffset k + 8),[]⟩,
   ⟨address b.entry (guardOffset k + 10),fetchWidth (address b.entry (guardOffset k + 10)) (guardOffset k + 10),[]⟩]

theorem boundsScope (k : InnerField) (e : Loaded l a) : Scoped .linuxRV a.b (boundsLog k a.b) := by
  have g := e.geometry
  have max : guardOffset k ≤ 1036 := by cases k <;> decide
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := guardOffset k + 0)
    (by change (guardOffset k + 0) + _ ≤ 1482;have := (fw (guardOffset k + 0)).2;omega) (fw (guardOffset k + 0)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := guardOffset k + 4)
    (by change (guardOffset k + 4) + _ ≤ 1482;have := (fw (guardOffset k + 4)).2;omega) (fw (guardOffset k + 4)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := guardOffset k + 8)
    (by change (guardOffset k + 8) + _ ≤ 1482;have := (fw (guardOffset k + 8)).2;omega) (fw (guardOffset k + 8)).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := guardOffset k + 10)
    (by change (guardOffset k + 10) + _ ≤ 1482;have := (fw (guardOffset k + 10)).2;omega) (fw (guardOffset k + 10)).1 noAccess) ?_
  exact .empty

structure FieldAt (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (off : Nat) (cur last : Address)
    (q : Offers) (mark : Address) : Prop where
  scan : ScanAt l a s off q mark
  start : HasWord s 10 cur
  stop : HasWord s 11 last

theorem bounds (k : InnerField) (e : Loaded l a) (c : Children RAMMachine)
    (h : FieldAt l a s (guardOffset k) cur last q mark)
    (input : Window a.b (bytes a s) cur last xs ys) :
    ∃ t, Route engine .linuxRV a.b c ((boundsLog k a.b).map Observation.step) s t ∧
      FieldAt l a t (if xs.length < 2 then 1412 else wordOffset k.reader) cur last q mark ∧
      bytes a t = bytes a s ∧ HasWord t 13 2 ∧
      (∀ {v}, HasWord s 19 v → HasWord t 19 v) ∧
      ∀ {v}, HasWord s 23 v → HasWord t 23 v := by
  have g := h.scan
  have f := g.exit
  have ordered : cur.toNat ≤ last.toNat := by have := input.extent;omega
  have p0 : At (a := a) l s (guardOffset k+0) := f.pc
  have branch := one_bltu e p0 (lhs := 11) (rhs := 10) (target := 1412)
    (by cases k <;> decide +kernel) (boundStep0 k s (e.controls _ p0.frame).2.2) (backwardsDisp k) _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) h.stop h.start rfl
    (by unfold address;rw [BitVec.add_assoc];cases k <;> rfl) (by decide)
  simp only [decide_eq_true_eq,if_neg (Nat.not_lt.mpr ordered)] at branch
  let u := skipStep l.actualEntry (guardOffset k+0) s
  have wd0 : instructionWidth (guardOffset k+0) = 4 := by cases k <;> rfl
  have p1 : At (a := a) l u (guardOffset k+4) := by
    have t := branch.2
    rw [wd0] at t
    exact t
  obtain ⟨r1,p2⟩ := one_sub e p1 (lhs := 11) (rhs := 10) (dst := 12)
    (by cases k <;> decide +kernel) (boundStep4 k u (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h.stop.skip h.start.skip rfl
  let v := regStep l.actualEntry (guardOffset k+4) u 12 (last-cur)
  have wd1 : instructionWidth (guardOffset k+4) = 4 := by cases k <;> rfl
  rw [wd1] at p2
  change At (a := a) l v (guardOffset k+8) at p2
  obtain ⟨r2,p3⟩ := one_reg e p2 (n := 13) (by cases k <;> decide +kernel)
    (boundStep8 k v (e.controls _ p2.frame).2.1) (validReg _ (by decide)) 2
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister])) rfl
  let w := regStep l.actualEntry (guardOffset k+8) v 13 2
  have wd2 : instructionWidth (guardOffset k+8) = 2 := by cases k <;> rfl
  rw [wd2] at p3
  change At (a := a) l w (guardOffset k+10) at p3
  have count : HasWord v 12 (last-cur) := word_set (validReg _ (by decide)) _
  have cmp := one_bltu e p3 (lhs := 12) (rhs := 13) (target := 1412)
    (by cases k <;> decide +kernel) (boundStep10 k w (e.controls _ p3.frame).2.2) (shortDisp k) _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (count.regKeep (by decide))
    (word_set (validReg _ (by decide)) _) rfl
    (by unfold address;rw [BitVec.add_assoc];cases k <;> rfl) (by decide)
  have events :
      [observe (address l.actualEntry (guardOffset k+0)) (guardOffset k+0) s,
       observe (address l.actualEntry (guardOffset k+4)) (guardOffset k+4) u,
       observe (address l.actualEntry (guardOffset k+8)) (guardOffset k+8) v,
       observe (address l.actualEntry (guardOffset k+10)) (guardOffset k+10) w] =
      boundsLog k a.b := by rw [← e.located.entry];cases k <;> rfl
  have path := branch.1.path.append (r1.path.append (r2.path.append cmp.1.path))
  change Path engine .linuxRV a.b [_,_,_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (boundsScope k e)
  have wd3 : guardOffset k+10 + instructionWidth (guardOffset k+10) = wordOffset k.reader := by cases k <;> rfl
  rw [input.remaining,show (2 : Address).toNat = 2 by rfl,wd3] at cmp
  rw [input.remaining,show (2 : Address).toNat = 2 by rfl] at run
  have keep {j : Nat} {v : Address} (ne12 : xreg j ≠ xreg 12) (ne13 : xreg j ≠ xreg 13)
      (before : HasWord s j v) : HasWord w j v :=
    (before.skip.regKeep ne12).regKeep ne13
  have w2 : HasWord w 2 (a.b.fp .linuxRV) := keep (j := 2) (by decide) (by decide) f.sp
  have w9 : HasWord w 9 a.b.connection := keep (j := 9) (by decide) (by decide) g.conn
  have w20 : HasWord w 20 a.b.stop := keep (j := 20) (by decide) (by decide) g.limit
  have w26 : HasWord w 26 a.b.work := keep (j := 26) (by decide) (by decide) g.work
  have w18 : HasWord w 18 a.b.tls := keep (j := 18) (by decide) (by decide) g.tls
  have w25 : HasWord w 25 a.b.stateBase := keep (j := 25) (by decide) (by decide) g.base
  have w22 : HasWord w 22 (chosenKey a.b q) := keep (j := 22) (by decide) (by decide) g.key
  have w24 : HasWord w 24 (chosenGroup q) := keep (j := 24) (by decide) (by decide) g.group
  have w21 : HasWord w 21 (indicators q) := keep (j := 21) (by decide) (by decide) g.flags
  have w10 : HasWord w 10 cur := keep (j := 10) (by decide) (by decide) h.start
  have w11 : HasWord w 11 last := keep (j := 11) (by decide) (by decide) h.stop
  have two : HasWord w 13 2 := word_set (validReg _ (by decide)) _
  by_cases short : xs.length < 2
  · simp only [decide_eq_true_eq,if_pos short] at cmp run ⊢
    refine ⟨_,run,⟨⟨⟨cmp.2,w2.jump,f.bank⟩,g.outside,g.deferred,w9.jump,w20.jump,
      w26.jump,w18.jump,w25.jump,w22.jump,w24.jump,w21.jump,g.params⟩,w10.jump,w11.jump⟩,rfl,two.jump,?_,?_⟩
    · intro v hv;exact (keep (j := 19) (by decide) (by decide) hv).jump
    · intro v hv;exact (keep (j := 23) (by decide) (by decide) hv).jump
  · simp only [decide_eq_true_eq,if_neg short] at cmp run ⊢
    refine ⟨_,run,⟨⟨⟨cmp.2,w2.skip,f.bank⟩,g.outside,g.deferred,w9.skip,w20.skip,
      w26.skip,w18.skip,w25.skip,w22.skip,w24.skip,w21.skip,g.params⟩,w10.skip,w11.skip⟩,rfl,two.skip,?_,?_⟩
    · intro v hv;exact (keep (j := 19) (by decide) (by decide) hv).skip
    · intro v hv;exact (keep (j := 23) (by decide) (by decide) hv).skip

end Quic.OnClientHello.RISCV64.Inner
