import Proofs.QuicTPReadRISCV64IntegerCheckSites

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

def exactLog (b : Buffers) : List Event :=
  [⟨address b.entry 392,fetchWidth (address b.entry 392) 392,[]⟩]

theorem exactScope (e : Loaded l a) : Scoped .linuxRV a.b (exactLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 392)
    (by change 392 + _ ≤ 1088;have := (fw 392).2;omega) (fw 392).1 noAccess) ?_
  exact .empty

theorem checkEnd {ptr value : Address} (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 392 cur wire q) (args : IntegerArgs a s key last)
    (pos : HasWord s 10 ptr) (val : HasWord s 11 value) :
    ∃ t, Route engine .linuxRV a.b c ((exactLog a.b).map Observation.step) s t ∧
      LoopAt l a t (if ptr ≠ last then 1054 else 396) cur wire q ∧
      IntegerArgs a t key last ∧ HasWord t 11 value := by
  have r := one_branch e h.pc (lhs := 10) (rhs := 24) (target := 1054)
    (by decide +kernel) (exactOpDecode0 s (e.controls _ h.pc.frame).2.2) .ne 662 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) pos args.finish rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have log : [observe (address l.actualEntry 392) 392 s] = exactLog a.b := by
    rw [← e.located.entry];rfl
  have path := r.1.path
  rw [log] at path
  have run := Route.block (c := c) path (exactScope e)
  have cond : Quic.HeapFree.RISCV64.Condition.holds .ne ptr last = decide (ptr ≠ last) := by
    apply Bool.eq_iff_iff.mpr
    simp [Quic.HeapFree.RISCV64.Condition.holds]
  rw [cond] at r run
  by_cases bad : ptr ≠ last
  · simp only [decide_eq_true_eq,if_pos bad] at r run ⊢
    exact ⟨_,run,h.jump r.2,⟨args.tag.jump,args.finish.jump⟩,val.jump⟩
  · simp only [decide_eq_true_eq,if_neg bad] at r run ⊢
    exact ⟨_,run,h.skip r.2,⟨args.tag.skip,args.finish.skip⟩,val.skip⟩

end Quic.TPRead.RISCV64
