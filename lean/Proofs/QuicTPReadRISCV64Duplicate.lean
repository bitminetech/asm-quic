import Proofs.QuicTPReadRISCV64Bit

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
variable {q : Pending} {id n : Varint}

theorem checkDuplicate (e : Loaded l a) (c : Children RAMMachine)
    (h : LoopAt l a s 260 cur wire q)
    (args : Payload a s cur id n) (known : id.val ≤ 16) :
    ∃ t, Route engine .linuxRV a.b c ((duplicateLog a.b).map Observation.step) s t ∧
      LoopAt l a t (if id.val ∈ q.seen then 1054 else 274) cur wire q ∧
      Payload a t cur id n ∧ HasWord t 5 (bit id.val) := by
  obtain ⟨r0,p1⟩ := one_addi e h.pc (src := 0) (dst := 5) (by decide +kernel)
    (duplicateOpDecode0 s (e.controls _ h.pc.frame).2.1) (.inl rfl) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  rw [show (0 : Address) + sign_extend (m := 64) (1 : BitVec 12) = 1 by rfl] at r0 p1
  let u := regStep l.actualEntry 260 s 5 1
  change At (a := a) l u 262 at p1
  have one : HasWord u 5 1 := word_set (validReg _ (by decide)) _
  obtain ⟨r1,p2⟩ := one_sll e p1 (lhs := 5) (rhs := 22) (dst := 5) (by decide +kernel)
    (duplicateOpDecode1 u (e.controls _ p1.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ one (args.key.regKeep (by decide)) rfl
  erw [shiftedBit id known] at r1 p2
  let v := regStep l.actualEntry 262 u 5 (bit id.val)
  change At (a := a) l v 266 at p2
  have key : HasWord v 5 (bit id.val) := word_set (validReg _ (by decide)) _
  obtain ⟨r2,p3⟩ := one_and e p2 (lhs := 21) (rhs := 5) (dst := 6) (by decide +kernel)
    (duplicateOpDecode2 v (e.controls _ p2.frame).2.2)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _
    ((h.seen.regKeep (by decide)).regKeep (by decide)) key rfl
  let w := regStep l.actualEntry 266 v 6 (mask q.seen &&& bit id.val)
  change At (a := a) l w 270 at p3
  have value : HasWord w 6 (mask q.seen &&& bit id.val) := word_set (validReg _ (by decide)) _
  have keep (j : Nat) (x : Address) (h5 : xreg j ≠ xreg 5) (h6 : xreg j ≠ xreg 6)
      (r : HasWord s j x) : HasWord w j x := ((r.regKeep h5).regKeep h5).regKeep h6
  have tag := keep _ _ (by decide) (by decide) args.key
  have len := keep _ _ (by decide) (by decide) args.len
  have endPtr := keep _ _ (by decide) (by decide) args.finish
  have stage : LoopAt l a w 270 cur wire q := by
    refine ⟨p3,?_,?_,?_,?_,?_,?_⟩
    · exact keep _ _ (by decide) (by decide) h.sp
    · exact keep _ _ (by decide) (by decide) h.conn
    · exact keep _ _ (by decide) (by decide) h.cursor
    · exact keep _ _ (by decide) (by decide) h.stop
    · exact keep _ _ (by decide) (by decide) h.seen
    · rw [show bytes a w = bytes a v from bytesReg,show bytes a v = bytes a u from bytesReg,
        show bytes a u = bytes a s from bytesReg]
      exact h.mem
  have r3 := one_branch e p3 (lhs := 6) (rhs := 0) (target := 1054)
    (by decide +kernel) (duplicateOpDecode3 w (e.controls _ p3.frame).2.2) .ne 784 _ 0
    (.inr (validReg _ (by decide))) (.inl rfl) value rfl rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  have log : [observe (address l.actualEntry 260) 260 s,observe (address l.actualEntry 262) 262 u,
      observe (address l.actualEntry 266) 266 v,observe (address l.actualEntry 270) 270 w] = duplicateLog a.b := by
    rw [← e.located.entry];rfl
  have path := r0.path.append (r1.path.append (r2.path.append r3.1.path))
  change Path engine .linuxRV a.b [_,_,_,_] s _ at path
  rw [log] at path
  have run := Route.block (c := c) path (duplicateScope e)
  have cond : Quic.HeapFree.RISCV64.Condition.holds .ne (mask q.seen &&& bit id.val) 0 =
      decide (id.val ∈ q.seen) := by
    apply Bool.eq_iff_iff.mpr
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,ne_eq,test_mask _ _ known]
    simp
  rw [cond] at run r3
  by_cases dup : id.val ∈ q.seen
  · simp only [decide_eq_true_eq,if_pos dup] at r3 run ⊢
    exact ⟨_,run,stage.jump r3.2,⟨tag.jump,len.jump,endPtr.jump⟩,(key.regKeep (by decide)).jump⟩
  · simp only [decide_eq_true_eq,if_neg dup] at r3 run ⊢
    exact ⟨_,run,stage.skip r3.2,⟨tag.skip,len.skip,endPtr.skip⟩,(key.regKeep (by decide)).skip⟩

end Quic.TPRead.RISCV64
