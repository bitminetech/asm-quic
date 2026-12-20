import Proofs.QuicStreamFrameGateProtect
import Expected.QuicStreamFrameRISCV64GateImage
import Proofs.QuicStreamFrameRISCV64Count

noncomputable section
namespace Quic.StreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

def testSpareLog (b : Buffers) : List Event :=
  [⟨address b.entry 174,fetchWidth (address b.entry 174) 174,[]⟩]

theorem testSpareScope (e : Loaded l a) : Scoped .linuxRV a.b (testSpareLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 174)
    (by change 174 + _ ≤ 424;have := (fw 174).2;omega) (fw 174).1 noAccess) ?_
  exact .empty

def clipLog (b : Buffers) : List Event :=
  [⟨address b.entry 178,fetchWidth (address b.entry 178) 178,[]⟩,
   ⟨address b.entry 180,fetchWidth (address b.entry 180) 180,[]⟩]

theorem clipScope (e : Loaded l a) : Scoped .linuxRV a.b (clipLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 178)
    (by change 178 + _ ≤ 424;have := (fw 178).2;omega) (fw 178).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 180)
    (by change 180 + _ ≤ 424;have := (fw 180).2;omega) (fw 180).1 noAccess) ?_
  exact .empty

variable {fit : representable a.b.q}

theorem testSpare (e : Loaded l a) (prior : Offer l a fit s 174 a.b.q.count a.b.q.fin)
    (rem : HasWord s 7 (spareWord a.b.q fit)) :
    ∃ t, Path engine .linuxRV a.b (testSpareLog a.b) s t ∧
      Offer l a fit t (if spare a.b.q fit = 0 then 386 else 178) a.b.q.count a.b.q.fin ∧
      HasWord t 7 (spareWord a.b.q fit) ∧ bytes a t = bytes a s := by
  have h := prior.active
  have zero : spareWord a.b.q fit = 0 ↔ spare a.b.q fit = 0 := by
    rw [← BitVec.toNat_inj,spareNat];rfl
  have step := one_branch e h.pc (lhs := 7) (rhs := 0) (target := 386) (by decide +kernel)
    (inst174 s (e.controls _ h.pc.frame).2.2) .eq 212 _ 0 (.inr (validReg _ (by decide))) (.inl rfl)
    rem rfl rfl (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have test : Quic.HeapFree.RISCV64.Condition.eq.holds (spareWord a.b.q fit) 0 =
      decide (spare a.b.q fit = 0) := decide_eq_decide.mpr zero
  simp only [test] at step
  rw [testSpareLog,e.located.entry]
  by_cases none : spare a.b.q fit = 0
  · simp only [none,decide_true,if_true] at step ⊢
    refine ⟨_,step.1.path,⟨h.jumpNext step.2,?_,?_,?_,?_,?_⟩,?_,rfl⟩
    · exact jump_keeps prior.header (by decide) (by decide)
    · exact jump_keeps prior.room (by decide) (by decide)
    · exact jump_keeps prior.start (by decide) (by decide)
    · exact jump_keeps prior.count (by decide) (by decide)
    · exact jump_keeps prior.flag (by decide) (by decide)
    · exact jump_keeps rem (by decide) (by decide)
  · simp only [none,decide_false,Bool.false_eq_true,if_false] at step ⊢
    exact ⟨_,step.1.path,⟨h.skipNext step.2,prior.header.skip,prior.room.skip,prior.start.skip,
      prior.count.skip,prior.flag.skip⟩,rem.skip,rfl⟩

theorem clip (e : Loaded l a) (prior : Offer l a fit s 178 a.b.q.count a.b.q.fin)
    (rem : HasWord s 7 (spareWord a.b.q fit)) :
    ∃ t, Path engine .linuxRV a.b (clipLog a.b) s t ∧
      Offer l a fit t 182 (spare a.b.q fit) false ∧ bytes a t = bytes a s := by
  have h := prior.active
  obtain ⟨move,p1⟩ := one_add e h.pc (lhs := 0) (rhs := 7) (dst := 24) (by decide +kernel)
    (inst178 s (e.controls _ h.pc.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall]) 0 _ rfl rem rfl
  rw [show (0:Address) + spareWord a.b.q fit = spareWord a.b.q fit by simp] at move p1
  let u := regStep l.actualEntry 178 s 24 (spareWord a.b.q fit)
  change At (a := a) l u 180 s at p1
  have a1 : Active l a u 180 := h.savedNext p1 (.inr rfl)
  have value : HasWord u 24 (spareWord a.b.q fit) := word_set (validReg _ (by decide)) _
  obtain ⟨clear,p2⟩ := one_addi e p1 (src := 0) (dst := 28) (by decide +kernel)
    (inst180 u (e.controls _ p1.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  rw [clipLog,e.located.entry]
  refine ⟨_,move.path.append clear.path,⟨a1.regNext p2 (by decide),?_,?_,?_,?_,?_⟩,rfl⟩
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    exact prior.header
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    exact prior.room
  · iterate 2 (apply HasWord.regKeep _ (by decide))
    exact prior.start
  · exact value.regKeep (by decide)
  · exact word_set (validReg _ (by decide)) _

end Quic.StreamFrame.RISCV64
