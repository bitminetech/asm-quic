import Proofs.QuicFrameStreamRISCV64Byte

noncomputable section
namespace Quic.FrameStream.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.FrameStream.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.HeapFree.RISCV64 (Condition)

def gateLog (p : Buffers) : List Event :=
  [⟨p.entry + 50, 2, []⟩,
   ⟨p.entry + 52, 4, []⟩,
   ⟨p.entry + 56, 4, []⟩]

theorem gate (e : Loaded load a) {xs : List Address} {k : Address} {i : Nat}
    (q : Reading a xs k i s) (p22 : At (a := a) load s 50) :
    ∃ t, Runs a (gateLog (buffers a)) s t ∧ Produced a xs k i 0 t ∧
      At (a := a) load t (if BitVec.ofNat 64 a.input.q.kind &&& k = 0#64 then 120 else 60) := by
  have h := q.fixed
  have c := h.base
  obtain ⟨r22,p23⟩ := one_addi e p22 (by decide) (src := 0) (dst := 15)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 0 rfl
  let u23 := regStep load.actualEntry 50 s 15 0
  change At (a := a) load u23 52 at p23
  obtain ⟨r23,p24⟩ := one_and e p23 (by decide) (lhs := 20) (rhs := 6) (dst := 7)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ (h.kind.regKeep (by decide)) (h.mask.regKeep (by decide)) rfl
  let u24 := regStep load.actualEntry 52 u23 7 (BitVec.ofNat 64 a.input.q.kind &&& k)
  change At (a := a) load u24 56 at p24
  have test : HasWord u24 7 (BitVec.ofNat 64 a.input.q.kind &&& k) := word_set (validReg _ (by decide)) _
  have path := one_branch e p24 (by decide) (lhs := 7) (rhs := 0) (target := 120)
    .eq 64 _ 0#64 (.inr (validReg _ (by decide))) (.inl rfl) test rfl rfl (pc_relative _ _ rfl) (by decide)
  simp only [Condition.holds,decide_eq_true_eq] at path
  by_cases b : BitVec.ofNat 64 a.input.q.kind &&& k = 0#64
  · rw [if_pos b,if_pos b] at path
    rw [if_pos b]
    obtain ⟨r24,p25⟩ := path
    have run := r22.append (r23.append r24)
    refine ⟨_,?_,⟨⟨⟨⟨c.frame.mem p25.frame rfl,c.view,c.spill,(((c.sp).regKeep (by decide)).regKeep (by decide)).jump⟩,
    h.words,
    (((h.state).regKeep (by decide)).regKeep (by decide)).jump,
    (((h.packet).regKeep (by decide)).regKeep (by decide)).jump,
    (((h.output).regKeep (by decide)).regKeep (by decide)).jump,
    (((h.kind).regKeep (by decide)).regKeep (by decide)).jump,
    (((h.stop).regKeep (by decide)).regKeep (by decide)).jump,
    (((h.src).regKeep (by decide)).regKeep (by decide)).jump,
    (((h.ptr).regKeep (by decide)).regKeep (by decide)).jump,
    (((h.mask).regKeep (by decide)).regKeep (by decide)).jump,
    h.init.write.write.jump⟩,
      (((q.cursor).regKeep (by decide)).regKeep (by decide)).jump⟩,((word_set (n := 15) (validReg _ (by decide)) _).regKeep (by decide)).jump⟩,p25⟩
    simpa only [observe,gateLog,e.entry,e.width,List.cons_append,List.nil_append] using run
  · rw [if_neg b,if_neg b] at path
    rw [if_neg b]
    obtain ⟨r24,p25⟩ := path
    have run := r22.append (r23.append r24)
    refine ⟨_,?_,⟨⟨⟨⟨c.frame.mem p25.frame rfl,c.view,c.spill,(((c.sp).regKeep (by decide)).regKeep (by decide)).skip⟩,
    h.words,
    (((h.state).regKeep (by decide)).regKeep (by decide)).skip,
    (((h.packet).regKeep (by decide)).regKeep (by decide)).skip,
    (((h.output).regKeep (by decide)).regKeep (by decide)).skip,
    (((h.kind).regKeep (by decide)).regKeep (by decide)).skip,
    (((h.stop).regKeep (by decide)).regKeep (by decide)).skip,
    (((h.src).regKeep (by decide)).regKeep (by decide)).skip,
    (((h.ptr).regKeep (by decide)).regKeep (by decide)).skip,
    (((h.mask).regKeep (by decide)).regKeep (by decide)).skip,
    h.init.write.write.skip⟩,
      (((q.cursor).regKeep (by decide)).regKeep (by decide)).skip⟩,((word_set (n := 15) (validReg _ (by decide)) _).regKeep (by decide)).skip⟩,p25⟩
    simpa only [observe,gateLog,e.entry,e.width,List.cons_append,List.nil_append] using run

end Quic.FrameStream.RISCV64
