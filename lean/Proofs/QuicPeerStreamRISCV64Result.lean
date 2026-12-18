import Proofs.QuicPeerStreamRISCV64AfterLookup
import Proofs.QuicPeerStreamHit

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

def resultLog (p : Buffers) : List Event :=
  [⟨p.entry + 72, 4, [(.read,frameBase p + 120,8)]⟩,
   ⟨p.entry + 74, 2, []⟩,
   ⟨p.entry + 76, 4, []⟩]

theorem result (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 72))
    (status : HasWord s 10 (0)) (id : HasWord s 18 (BitVec.ofNat 64 a.input.id.val))
    {value : Address} (read : wordAt (bytes a s) (a.b.lookupOut .linuxRV) = value) :
    ∃ t, Runs a (resultLog (buffers a)) s t ∧ Control a (original a) t ∧
      bytes a t = bytes a s ∧
      t.regs.get? .PC = some (address (buffers a).entry (if value ≠ -1 then 186 else 80)) ∧
      HasWord t 10 (0) ∧ HasWord t 18 (BitVec.ofNat 64 a.input.id.val) ∧ HasWord t 13 (value) := by
  have cell := outputCell e
  have p29 := c.atPC e (off := 72) pc
  have r29 := one_load8 e p29 (by decide) (src := 2) (dst := 13)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ c.sp 120 rfl (a.b.lookupOut .linuxRV) (result_address a)
    ⟨.inr (.inr rfl),cell.aligned,.inr (.inr cell.read)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r29
  rw [mappedWord (a := a) (s := s) cell.fit rfl,read] at r29
  let u30 := regStep load.actualEntry 72 s 13 (value)
  have p30 : At (a := a) load u30 74 := r29.2
  have v30 : HasWord u30 13 (value) := word_set (validReg _ (by decide)) _
  have r30 := one_addi e p30 (by decide) (src := 0) (dst := 14)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 rfl (-1) rfl
  let u31 := regStep load.actualEntry 74 u30 14 (-1)
  have p31 : At (a := a) load u31 76 := r30.2
  have v31 : HasWord u31 14 (-1) := word_set (validReg _ (by decide)) _
  have br := one_branch e p31 (by decide) (lhs := 13) (rhs := 14) (target := 186)
    .ne 110 value (-1) (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (v30.regKeep (by decide)) v31 rfl
    (pc_relative _ _ rfl) (by decide)
  by_cases h : value ≠ -1
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_pos h,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := jumpStep load.actualEntry 76 u31 (address load.actualEntry 186)
    have atV : At (a := a) load v 186 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      jump_keeps ((c.sp.regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),jump_keeps ((c.state.regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),jump_keeps ((c.output.regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),jump_keeps ((c.conn.regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),c.owner⟩,rfl,?_,
      jump_keeps ((status.regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),jump_keeps ((id.regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),jump_keeps (v30.regKeep (by decide)) (by decide) (by decide)⟩
    · have run := (r29.1.append r30.1).append t.1
      simp only [observe,e.width,List.cons_append,List.nil_append,reg2 c.sp] at run
      unfold resultLog
      rw [e.entry]
      exact run
    · rw [e.entry,if_pos h]
      exact atV.pc
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_pos h,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := skipStep load.actualEntry 76 u31
    have atV : At (a := a) load v 80 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      skip_keeps ((c.sp.regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),skip_keeps ((c.state.regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),skip_keeps ((c.output.regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),skip_keeps ((c.conn.regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),c.owner⟩,rfl,?_,
      skip_keeps ((status.regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),skip_keeps ((id.regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),skip_keeps (v30.regKeep (by decide)) (by decide) (by decide)⟩
    · have run := (r29.1.append r30.1).append t.1
      simp only [observe,e.width,List.cons_append,List.nil_append,reg2 c.sp] at run
      unfold resultLog
      rw [e.entry]
      exact run
    · rw [e.entry,if_neg h]
      exact atV.pc

end Quic.PeerStream.RISCV64
