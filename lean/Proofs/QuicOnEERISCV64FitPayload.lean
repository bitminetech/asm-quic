import Proofs.QuicOnEERISCV64PayloadSites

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

open Quic.TPRead (Wire)
variable {q : Pending} {mark cur : Address} {xs : Wire} {tag n : Nat}

def fitLog (b : Buffers) : List Event :=
  [⟨address b.entry 212,fetchWidth (address b.entry 212) 212,[]⟩,
   ⟨address b.entry 216,fetchWidth (address b.entry 216) 216,[]⟩]

theorem fitScope (e : Loaded l a) : Scoped .linuxRV a.b (fitLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 212)
    (by change 212 + _ ≤ 388;have := (fw 212).2;omega) (fw 212).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 216)
    (by change 216 + _ ≤ 388;have := (fw 216).2;omega) (fw 216).1 noAccess) ?_
  exact .empty

theorem fitPayload (e : Loaded l a) (c : Children RAMMachine)
    (h : ValueAt l a s 212 cur xs q mark n) (key : TagAt s tag) :
    ∃ t, Route engine .linuxRV a.b c ((fitLog a.b).map Observation.step) s t ∧
      ValueAt l a t (if xs.length < n then 340 else 220) cur xs q mark n ∧
      TagAt t tag := by
  have g := h.scan
  have f := g.exit
  have count : (BitVec.ofNat 64 n).toNat = n := by
    have := h.bound
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]
  obtain ⟨r0,p1⟩ := one_sub e f.pc (lhs := 20) (rhs := 10) (dst := 5)
    (by decide +kernel) (inst212 s (e.controls _ f.pc.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ g.limit h.next rfl
  let u := regStep l.actualEntry 212 s 5 (a.b.stop-cur)
  change At (a := a) l u 216 at p1
  have g1 : ScanAt l a u 216 q mark := g.afterReg p1 (by decide)
  have diff : HasWord u 5 (a.b.stop-cur) := word_set (validReg _ (by decide)) _
  have value : HasWord u 11 (BitVec.ofNat 64 n) := h.value.regKeep (by decide)
  have next : HasWord u 10 cur := h.next.regKeep (by decide)
  have savedKey : HasWord u 22 (BitVec.ofNat 64 tag) := HasWord.regKeep key (by decide)
  have cmp := one_bltu e p1 (lhs := 5) (rhs := 11) (target := 340)
    (by decide +kernel) (inst216 u (e.controls _ p1.frame).2.2) 124 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) diff value rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have events : [observe (address l.actualEntry 212) 212 s,observe (address l.actualEntry 216) 216 u] =
      fitLog a.b := by rw [← e.located.entry];rfl
  have path := r0.path.append cmp.1.path
  change Path engine .linuxRV a.b [_,_] s _ at path
  rw [events] at path
  have run := Route.block (c := c) path (fitScope e)
  rw [h.input.remaining,count] at cmp run
  by_cases large : xs.length < n
  · simp only [decide_eq_true_eq,if_pos large] at cmp run ⊢
    refine ⟨_,run,⟨⟨⟨cmp.2,g1.exit.sp.jump,g1.exit.bank⟩,g1.outside,g1.deferred,
      g1.conn.jump,g1.limit.jump,g1.work.jump,g1.flags.jump,?_⟩,h.input,next.jump,value.jump,h.bound⟩,
      savedKey.jump⟩
    intro data valid
    obtain ⟨lo,hi⟩ := g1.params data valid
    exact ⟨lo.jump,hi.jump⟩
  · simp only [decide_eq_true_eq,if_neg large] at cmp run ⊢
    refine ⟨_,run,⟨⟨⟨cmp.2,g1.exit.sp.skip,g1.exit.bank⟩,g1.outside,g1.deferred,
      g1.conn.skip,g1.limit.skip,g1.work.skip,g1.flags.skip,?_⟩,h.input,next.skip,value.skip,h.bound⟩,
      savedKey.skip⟩
    intro data valid
    obtain ⟨lo,hi⟩ := g1.params data valid
    exact ⟨lo.skip,hi.skip⟩

end Quic.OnEE.RISCV64
