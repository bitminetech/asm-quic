import Proofs.QuicOnClientHelloRISCV64BlockSites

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

def blockCompareLog (b : Buffers) : List Event :=
  [⟨address b.entry 448,fetchWidth (address b.entry 448) 448,[]⟩,
   ⟨address b.entry 452,fetchWidth (address b.entry 452) 452,[]⟩]

theorem blockCompareScope (e : Loaded l a) : Scoped .linuxRV a.b (blockCompareLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 448)
    (by change 448 + _ ≤ 1482;have := (fw 448).2;omega) (fw 448).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 452)
    (by change 452 + _ ≤ 1482;have := (fw 452).2;omega) (fw 452).1 noAccess) ?_
  exact .empty

open Quic.TPRead (Wire)

theorem compareLength (e : Loaded l a) (c : Children RAMMachine) {n : Nat} {cur mask : Address} {xs : Wire}
    (h : PrefixAt l a s cur mask xs 448) (value : HasWord s 11 (BitVec.ofNat 64 n))
    (bound : n < 65536) :
    ∃ t, Route engine .linuxRV a.b c ((blockCompareLog a.b).map Observation.step) s t ∧
      PrefixAt l a t cur mask xs (if n = xs.length then 456 else 1412) := by
  have eq := h.tail.matches bound
  have p0 := h.exit.pc
  obtain ⟨r0,p1⟩ := one_sub e p0 (lhs := 20) (rhs := 10) (dst := 5)
    (by decide +kernel) (inst448 s (e.controls _ p0.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ h.limit h.next rfl
  let u := regStep l.actualEntry 448 s 5 (a.b.stop-cur)
  change At (a := a) l u 452 at p1
  have diff : HasWord u 5 (a.b.stop-cur) := word_set (validReg _ (by decide)) _
  have cmp := one_branch e p1 (lhs := 5) (rhs := 11) (target := 1412)
    (by decide +kernel) (inst452 u (e.controls _ p1.frame).2.2) .ne 960 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    diff (value.regKeep (by decide)) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 448) 448 s,observe (address l.actualEntry 452) 452 u] =
      blockCompareLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append cmp.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (blockCompareScope e)
  have w2 : HasWord u 2 (a.b.fp .linuxRV) := h.exit.sp.regKeep (by decide)
  have w9 : HasWord u 9 a.b.connection := h.conn.regKeep (by decide)
  have w20 : HasWord u 20 a.b.stop := h.limit.regKeep (by decide)
  have w26 : HasWord u 26 a.b.work := h.work.regKeep (by decide)
  have w18 : HasWord u 18 a.b.tls := h.tls.regKeep (by decide)
  have w25 : HasWord u 25 a.b.stateBase := h.base.regKeep (by decide)
  have w22 : HasWord u 22 0 := h.key.regKeep (by decide)
  have w24 : HasWord u 24 0 := h.group.regKeep (by decide)
  have w21 : HasWord u 21 mask := h.flags.regKeep (by decide)
  have w10 : HasWord u 10 cur := h.next.regKeep (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,Ne,eq] at cmp run
  by_cases same : n = xs.length
  · simp only [if_pos same,if_neg (show ¬ n ≠ xs.length from fun bad => bad same)] at cmp run ⊢
    exact ⟨_,run,⟨cmp.2,w2.skip,h.exit.bank⟩,h.outside,h.tail,w9.skip,w20.skip,w26.skip,w18.skip,w25.skip,w22.skip,w24.skip,w21.skip,w10.skip⟩
  · simp only [if_neg same,if_pos same] at cmp run ⊢
    exact ⟨_,run,⟨cmp.2,w2.jump,h.exit.bank⟩,h.outside,h.tail,w9.jump,w20.jump,w26.jump,w18.jump,w25.jump,w22.jump,w24.jump,w21.jump,w10.jump⟩

end Quic.OnClientHello.RISCV64
