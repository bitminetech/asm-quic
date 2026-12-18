import Proofs.QuicOnStopSendingRISCV64Return
import Proofs.QuicOnStopSendingSlot


noncomputable section
namespace Quic.OnStopSending.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStopSending.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def checkLog (p : Buffers) : List Event :=
  [⟨p.entry + 34, 4, [ (.read,p.output+8,8)]⟩,
   ⟨p.entry + 38, 2, []⟩]

structure Tested (a : Invocation) (s : RAMMachine) (off : Nat) : Prop where
  base : Epilogue a (bytes a s) s
  pc : s.regs.get? .PC = some (address (buffers a).entry off)
  status : HasWord s 10 0
  state : HasWord s 9 a.b.state
  output : HasWord s 18 a.b.output
  errorCode : HasWord s 19 (BitVec.ofNat 64 a.input.errorCode.val)
  slot : HasWord s 11 (selected a.input)

def destination (a : Invocation) := if (resolved a.input).offset = 0 then 106 else 40

theorem test (e : Loaded load a) (r : Resumed a s) (h : Resolved a s) :
    ∃ t, Runs a (checkLog (buffers a)) s t ∧ Tested a t (destination a) ∧ bytes a t = bytes a s := by
  have g := e.geometry
  have fit : (a.b.output+8).toNat + 8 ≤ 2^64 := subvalid g.answer g.answerWords.2.1
  have zero : selected a.input = 0#64 ↔ (resolved a.input).offset = 0 := selected_zero a.input g
  have val : wordAt (bytes a s) (a.b.output+8) = selected a.input := h.offset
  have c := r.base
  have p := c.atPC e r.pc
  have step := one_load8 e p (by decide) (src := 18) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ r.output 8 rfl (a.b.output+8) rfl
    ⟨.inr (.inr rfl),g.answerWords.2.2.2,.inr (.inr (.inr g.answerWords.2.1))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at step
  rw [mappedWord (a := a) (s := s) fit rfl,val] at step
  let u := regStep load.actualEntry 34 s 11 (selected a.input)
  have atU : At (a := a) load u 38 := step.2
  have slot : HasWord u 11 (selected a.input) := word_set (validReg _ (by decide)) _
  have br := one_branch e atU (by decide) (lhs := 11) (rhs := 0) (target := 106)
    .eq 68 _ 0 (.inr (validReg _ (by decide))) (.inl rfl) slot rfl rfl (pc_relative _ _ rfl) (by decide)
  by_cases hit : (resolved a.input).offset = 0
  · have cmp : Quic.HeapFree.RISCV64.Condition.holds .eq (selected a.input) 0 = true := by
      simp [Quic.HeapFree.RISCV64.Condition.holds,zero,hit]
    simp only [cmp,Bool.false_eq_true,if_true,if_false] at br
    let v := jumpStep load.actualEntry 38 u (address load.actualEntry 106)
    have atV : At (a := a) load v 106 := br.2
    refine ⟨v,?_,⟨⟨c.frame.mem atV.frame rfl,fun _ _ => rfl,c.spill,
      jump_keeps (c.sp.regKeep (by decide)) (by decide) (by decide)⟩,?_,jump_keeps (r.status.regKeep (by decide)) (by decide) (by decide),
      jump_keeps (r.state.regKeep (by decide)) (by decide) (by decide),
      jump_keeps (r.output.regKeep (by decide)) (by decide) (by decide),jump_keeps (r.errorCode.regKeep (by decide)) (by decide) (by decide),
      jump_keeps slot (by decide) (by decide)⟩,rfl⟩
    · have run := step.1.append br.1
      simp only [observe,e.width,List.cons_append,List.nil_append,reg18 r.output] at run
      unfold checkLog
      rw [e.entry]
      exact run
    · rw [e.entry,destination,if_pos hit]
      exact atV.pc
  · have cmp : Quic.HeapFree.RISCV64.Condition.holds .eq (selected a.input) 0 = false := by
      simp [Quic.HeapFree.RISCV64.Condition.holds,zero,hit]
    simp only [cmp,Bool.false_eq_true,if_true,if_false] at br
    let v := skipStep load.actualEntry 38 u
    have atV : At (a := a) load v 40 := br.2
    refine ⟨v,?_,⟨⟨c.frame.mem atV.frame rfl,fun _ _ => rfl,c.spill,
      skip_keeps (c.sp.regKeep (by decide)) (by decide) (by decide)⟩,?_,skip_keeps (r.status.regKeep (by decide)) (by decide) (by decide),
      skip_keeps (r.state.regKeep (by decide)) (by decide) (by decide),
      skip_keeps (r.output.regKeep (by decide)) (by decide) (by decide),skip_keeps (r.errorCode.regKeep (by decide)) (by decide) (by decide),
      skip_keeps slot (by decide) (by decide)⟩,rfl⟩
    · have run := step.1.append br.1
      simp only [observe,e.width,List.cons_append,List.nil_append,reg18 r.output] at run
      unfold checkLog
      rw [e.entry]
      exact run
    · rw [e.entry,destination,if_neg hit]
      exact atV.pc

end Quic.OnStopSending.RISCV64
