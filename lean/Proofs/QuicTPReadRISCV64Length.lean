import Proofs.QuicTPReadRISCV64LengthSites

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

def lengthLog (b : Buffers) : List Event :=
  [⟨address b.entry 234,fetchWidth (address b.entry 234) 234,[]⟩,
   ⟨address b.entry 238,fetchWidth (address b.entry 238) 238,[]⟩,
   ⟨address b.entry 240,fetchWidth (address b.entry 240) 240,[]⟩,
   ⟨address b.entry 244,fetchWidth (address b.entry 244) 244,[]⟩]

theorem lengthScope (e : Loaded l a) : Scoped .linuxRV a.b (lengthLog a.b) := by
  have g := e.geometry
  have fw (j : Nat) : 0 < fetchWidth (address a.b.entry j) j ∧ fetchWidth (address a.b.entry j) j ≤ 4 := by
    unfold fetchWidth
    split <;> decide
  refine Scoped.cons (g.observed (d := 234)
    (by change 234 + _ ≤ 1088;have := (fw 234).2;omega) (fw 234).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 238)
    (by change 238 + _ ≤ 1088;have := (fw 238).2;omega) (fw 238).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 240)
    (by change 240 + _ ≤ 1088;have := (fw 240).2;omega) (fw 240).1 noAccess) ?_
  refine Scoped.cons (g.observed (d := 244)
    (by change 244 + _ ≤ 1088;have := (fw 244).2;omega) (fw 244).1 noAccess) ?_
  exact .empty

variable {q : Pending} {first len id : Address}

theorem lengthCheck (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 234 cur wire q) (nz : first ≠ 0)
    (src : HasWord s 10 first) (sizeWord : HasWord s 11 len)
    (tag : HasWord s 22 id) :
    ∃ t, Route engine .linuxRV a.b c ((lengthLog a.b).map Observation.step) s t ∧
      LoopAt l a t (if (a.b.stop-first).toNat < len.toNat then 1054 else 248) cur wire q ∧
      HasWord t 10 first ∧ HasWord t 23 len ∧ HasWord t 22 id := by
  have r0 := one_branch e h.pc (lhs := 10) (rhs := 0) (target := 1054)
    (by decide +kernel) (lengthOpDecode0 s (e.controls _ h.pc.frame).2.2) .eq 820 first 0
    (.inr (validReg _ (by decide))) (.inl rfl) src rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,nz,decide_false,Bool.false_eq_true,if_false] at r0
  let u := skipStep l.actualEntry 234 s
  have p1 : At (a := a) l u 238 := r0.2
  obtain ⟨r1,p2⟩ := one_add e p1 (lhs := 0) (rhs := 11) (dst := 23) (by decide +kernel)
    (lengthOpDecode1 u (e.controls _ p1.frame).2.1) (.inl rfl) (.inr (validReg _ (by decide)))
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 len rfl sizeWord.skip rfl
  rw [show (0 : Address) + len = len by simp] at r1 p2
  let v := regStep l.actualEntry 238 u 23 len
  change At (a := a) l v 240 at p2
  have n : HasWord v 23 len := word_set (validReg _ (by decide)) _
  obtain ⟨r2,p3⟩ := one_sub e p2 (lhs := 20) (rhs := 10) (dst := 5) (by decide +kernel)
    (lengthOpDecode2 v (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ (h.stop.skip.regKeep (by decide))
    (src.skip.regKeep (by decide)) rfl
  let w := regStep l.actualEntry 240 v 5 (a.b.stop-first)
  change At (a := a) l w 244 at p3
  have left : HasWord w 5 (a.b.stop-first) := word_set (validReg _ (by decide)) _
  have remaining : HasWord w 23 len := n.regKeep (by decide)
  have cursor : HasWord w 10 first := (src.skip.regKeep (by decide)).regKeep (by decide)
  have savedID : HasWord w 22 id := (tag.skip.regKeep (by decide)).regKeep (by decide)
  have stage : LoopAt l a w 244 cur wire q :=
    ⟨p3,(h.sp.skip.regKeep (by decide)).regKeep (by decide),
      (h.conn.skip.regKeep (by decide)).regKeep (by decide),
      (h.cursor.skip.regKeep (by decide)).regKeep (by decide),
      (h.stop.skip.regKeep (by decide)).regKeep (by decide),
      (h.seen.skip.regKeep (by decide)).regKeep (by decide),h.mem⟩
  have r3 := one_bltu e p3 (lhs := 5) (rhs := 23) (target := 1054)
    (by decide +kernel) (lengthOpDecode3 w (e.controls _ p3.frame).2.2) 810 _ _
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) left remaining rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have log : [observe (address l.actualEntry 234) 234 s,observe (address l.actualEntry 238) 238 u,
      observe (address l.actualEntry 240) 240 v,observe (address l.actualEntry 244) 244 w] = lengthLog a.b := by
    rw [← e.located.entry];rfl
  have path := r0.1.path.append (r1.path.append (r2.path.append r3.1.path))
  change Path engine .linuxRV a.b [_,_,_,_] s _ at path
  rw [log] at path
  have run := Route.block (c := c) path (lengthScope e)
  by_cases bad : (a.b.stop-first).toNat < len.toNat
  · simp only [decide_eq_true_eq,if_pos bad] at r3 run ⊢
    exact ⟨_,run,stage.jump r3.2,cursor.jump,remaining.jump,savedID.jump⟩
  · simp only [decide_eq_true_eq,if_neg bad] at r3 run ⊢
    exact ⟨_,run,stage.skip r3.2,cursor.skip,remaining.skip,savedID.skip⟩

end Quic.TPRead.RISCV64
