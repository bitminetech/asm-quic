import Proofs.QuicOnEERISCV64BlockHeader

noncomputable section
namespace Quic.OnEE.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnEE.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

def compareLog (b : Buffers) : List Event :=
  [⟨address b.entry 86,fetchWidth (address b.entry 86) 86,[]⟩,
   ⟨address b.entry 90,fetchWidth (address b.entry 90) 90,[]⟩]

theorem compareScope (e : Loaded l a) : Scoped .linuxRV a.b (compareLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 86)
    (by change 86 + _ ≤ 388;have := (fw 86).2;omega) (fw 86).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 90)
    (by change 90 + _ ≤ 388;have := (fw 90).2;omega) (fw 90).1 noAccess) ?_
  exact .empty

open Quic.TPRead (Wire)

theorem compareLength (e : Loaded l a) (c : Children RAMMachine) {n : Nat} {xs : Wire}
    (h : BlockAt l a s xs 86) (value : HasWord s 11 (BitVec.ofNat 64 n))
    (bound : n < 65536) :
    ∃ t, Route engine .linuxRV a.b c ((compareLog a.b).map Observation.step) s t ∧
      BlockAt l a t xs (if n = xs.length then 94 else 340) := by
  have eq := h.tail.matches bound
  have p0 := h.exit.pc
  obtain ⟨r0,p1⟩ := one_sub e p0 (lhs := 20) (rhs := 10) (dst := 5)
    (by decide +kernel) (inst86 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h.limit h.next rfl
  let u := regStep l.actualEntry 86 s 5 (a.b.stop-(a.b.start+2))
  change At (a := a) l u 90 at p1
  have diff : HasWord u 5 (a.b.stop-(a.b.start+2)) := word_set (validReg _ (by decide)) _
  have cmp := one_branch e p1 (lhs := 5) (rhs := 11) (target := 340)
    (by decide +kernel) (inst90 u (e.controls _ p1.frame).2.2) .ne 250 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    diff (value.regKeep (by decide)) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 86) 86 s,observe (address l.actualEntry 90) 90 u] =
      compareLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append cmp.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (compareScope e)
  have w2 : HasWord u 2 (a.b.fp .linuxRV) := h.exit.sp.regKeep (by decide)
  have w9 : HasWord u 9 a.b.connection := h.conn.regKeep (by decide)
  have w20 : HasWord u 20 a.b.stop := h.limit.regKeep (by decide)
  have w26 : HasWord u 26 a.b.work := h.work.regKeep (by decide)
  have w21 : HasWord u 21 0 := h.flags.regKeep (by decide)
  have w10 : HasWord u 10 (a.b.start+2) := h.next.regKeep (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,Ne,eq] at cmp run
  by_cases same : n = xs.length
  · simp only [if_pos same,if_neg (show ¬ n ≠ xs.length from fun bad => bad same)] at cmp run ⊢
    exact ⟨_,run,⟨cmp.2,w2.skip,h.exit.bank⟩,h.outside,h.tail,w9.skip,w20.skip,w26.skip,w21.skip,w10.skip⟩
  · simp only [if_neg same,if_pos same] at cmp run ⊢
    exact ⟨_,run,⟨cmp.2,w2.jump,h.exit.bank⟩,h.outside,h.tail,w9.jump,w20.jump,w26.jump,w21.jump,w10.jump⟩

end Quic.OnEE.RISCV64
