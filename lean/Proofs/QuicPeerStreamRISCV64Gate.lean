import Proofs.QuicPeerStreamRISCV64Mask
import Proofs.QuicPeerStreamDirection

noncomputable section
namespace Quic.PeerStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PeerStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def gateLog (p : Buffers) : List Event :=
  [⟨p.entry + 46, 2, []⟩,
   ⟨p.entry + 48, 4, []⟩,
   ⟨p.entry + 52, 4, []⟩]

theorem gate (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 46))
    (state : HasWord s 10 (a.b.state)) (req : HasWord s 11 (a.b.request))
    (id : HasWord s 18 (BitVec.ofNat 64 a.input.id.val)) :
    ∃ t, Runs a (gateLog (buffers a)) s t ∧ Control a (original a) t ∧
      bytes a t = bytes a s ∧ t.regs.get? .PC = some (address (buffers a).entry (if 2 ≤ a.input.id.val % 4 then 110 else 54)) ∧
      HasWord t 10 (a.b.state) ∧ HasWord t 11 (a.b.request) ∧
      HasWord t 18 (BitVec.ofNat 64 a.input.id.val) ∧ HasWord t 13 (0) := by
  have p20 := c.atPC e (off := 46) pc
  have r20 := one_addi e p20 (by decide) (src := 0) (dst := 13)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 rfl 0 rfl
  let u21 := regStep load.actualEntry 46 s 13 (0)
  have p21 : At (a := a) load u21 48 := r20.2
  have v21 : HasWord u21 13 (0) := word_set (validReg _ (by decide)) _
  have r21 := one_andi e p21 (by decide) (src := 18) (dst := 14)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (id.regKeep (by decide)) 2 rfl
  let u22 := regStep load.actualEntry 48 u21 14 (BitVec.ofNat 64 a.input.id.val &&& 2)
  have p22 : At (a := a) load u22 52 := r21.2
  have v22 : HasWord u22 14 (BitVec.ofNat 64 a.input.id.val &&& 2) := word_set (validReg _ (by decide)) _
  have br := one_branch e p22 (by decide) (lhs := 14) (rhs := 0) (target := 110)
    .ne 58 _ 0 (.inr (validReg _ (by decide))) (.inl rfl) v22 rfl rfl (pc_relative _ _ rfl) (by decide)
  by_cases h : 2 ≤ a.input.id.val % 4
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,directionMask,if_pos h,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := jumpStep load.actualEntry 52 u22 (address load.actualEntry 110)
    have atV : At (a := a) load v 110 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      jump_keeps ((c.sp.regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),jump_keeps ((c.state.regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),jump_keeps ((c.output.regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),jump_keeps ((c.conn.regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),c.owner⟩,rfl,?_,
      jump_keeps ((state.regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),jump_keeps ((req.regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),jump_keeps ((id.regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),jump_keeps (v21.regKeep (by decide)) (by decide) (by decide)⟩
    · have run := (r20.1.append r21.1).append t.1
      simp only [observe,e.width,List.cons_append,List.nil_append] at run
      unfold gateLog
      rw [e.entry]
      exact run
    · rw [e.entry,if_pos h]
      exact atV.pc
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,directionMask,if_pos h,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := skipStep load.actualEntry 52 u22
    have atV : At (a := a) load v 54 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      skip_keeps ((c.sp.regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),skip_keeps ((c.state.regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),skip_keeps ((c.output.regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),skip_keeps ((c.conn.regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),c.owner⟩,rfl,?_,
      skip_keeps ((state.regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),skip_keeps ((req.regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),skip_keeps ((id.regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),skip_keeps (v21.regKeep (by decide)) (by decide) (by decide)⟩
    · have run := (r20.1.append r21.1).append t.1
      simp only [observe,e.width,List.cons_append,List.nil_append] at run
      unfold gateLog
      rw [e.entry]
      exact run
    · rw [e.entry,if_neg h]
      exact atV.pc

end Quic.PeerStream.RISCV64
