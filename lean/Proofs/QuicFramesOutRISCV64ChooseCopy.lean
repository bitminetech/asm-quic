import Proofs.QuicFramesOutRISCV64PayloadSpill
import Proofs.QuicFramesOutRISCV64MoveUtil
import Proofs.QuicFramesOutCryptoPlan

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

variable {q : Quic.FramesOut.State}


def chooseCopyLog (b : Buffers) : List Event :=
  [⟨address b.entry 686,fetchWidth (address b.entry 686) 686,[]⟩,
   ⟨address b.entry 690,fetchWidth (address b.entry 690) 690,[]⟩,
   ⟨address b.entry 692,fetchWidth (address b.entry 692) 692,[]⟩]

theorem chooseCopyScope (e : Loaded l a) : Scoped .linuxRV a.b (chooseCopyLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth;split <;> decide
  refine Scoped.cons (g.observed (d := 686)
    (by change 686 + _ ≤ 1012;have := (fw 686).2;omega) (fw 686).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 690)
    (by change 690 + _ ≤ 1012;have := (fw 690).2;omega) (fw 690).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 692)
    (by change 692 + _ ≤ 1012;have := (fw 692).2;omega) (fw 692).1 noAccess) ?_
  exact .empty

private theorem chooseCopyAt {alignedPath : Prop} [Decidable alignedPath]
    (align : (a.b.atByte (payloadStart a.b q) ||| sourceAt a.b q) &&& 7 = 0 ↔ alignedPath)
    (e : Loaded l a) (before : Pointers l a s 686 q) :
    ∃ t, Path engine .linuxRV a.b (chooseCopyLog a.b) s t ∧
      Pointers l a t (if alignedPath then 694 else 704) q := by
  have h := before.active
  have p0 := h.atSite
  obtain ⟨r0,p1⟩ := one_or e p0 (by decide +kernel) (inst686 s (e.controls _ p0.frame).2.2)
    (lhs := 10) (rhs := 11) (dst := 12)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ before.dst before.src rfl
  let dst := a.b.atByte (payloadStart a.b q)
  let src := sourceAt a.b q
  let u := regStep l.actualEntry 686 s 12 (dst ||| src)
  change At (a := a) l u 690 at p1
  have h1 : Active l a u 690 (sizeCursor a.b q) := h.regNext p1 (by decide)
  have mix : HasWord u 12 (dst ||| src) := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_andi e p1 (by decide +kernel) (inst690 u (e.controls _ p1.frame).2.1)
    (src := 12) (dst := 12) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ mix 7 rfl
  let v := regStep l.actualEntry 690 u 12 (checkAlign dst src)
  change At (a := a) l v 692 at p2
  have h2 : Active l a v 692 (sizeCursor a.b q) := h1.regNext p2 (by decide)
  have mask : HasWord v 12 (checkAlign dst src) := word_set (validReg _ (by decide)) _
  have d1 : HasWord u 10 dst := before.dst.regKeep (by decide)
  have s1 : HasWord u 11 src := before.src.regKeep (by decide)
  have d2 : HasWord v 10 dst := d1.regKeep (by decide)
  have s2 : HasWord v 11 src := s1.regKeep (by decide)
  have run := one_branch e p2 (lhs := 12) (rhs := 0) (target := 704) (by decide +kernel)
    (inst692 v (e.controls _ p2.frame).2.1) .ne 12 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) mask rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  rw [chooseCopyLog,e.located.entry]
  have iff : checkAlign dst src = 0 ↔ alignedPath := align
  simp only [Condition.holds,decide_eq_true_eq,ne_eq,iff] at run
  by_cases ok : alignedPath
  · simp only [if_neg (show ¬ ¬alignedPath from fun bad => bad ok),if_pos ok] at run ⊢
    exact ⟨_,r0.path.append (r1.path.append run.1.path),h2.skipNext run.2,d2.skip,s2.skip,before.state⟩
  · simp only [if_neg ok,if_pos ok] at run ⊢
    exact ⟨_,r0.path.append (r1.path.append run.1.path),h2.jumpNext run.2,d2.jump,s2.jump,before.state⟩

theorem chooseCopy (e : Loaded l a) (before : Pointers l a s 686 q) :
    ∃ t, Path engine .linuxRV a.b (chooseCopyLog a.b) s t ∧
      Pointers l a t (if copyAligned a.b q (payloadStart a.b q) then 694 else 704) q :=
  chooseCopyAt (copyMask _ _ _) e before

end Quic.FramesOut.RISCV64
