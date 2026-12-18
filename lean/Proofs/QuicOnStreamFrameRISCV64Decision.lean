import Proofs.QuicOnStreamFrameRISCV64Assessed


noncomputable section
namespace Quic.OnStreamFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamFrame.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def decisionLog (p : Buffers) : List Event :=
  [⟨p.entry + 116, 4, [(.read,p.output,8)]⟩,
   ⟨p.entry + 120, 4, []⟩]

def afterCredit (a : Invocation) : Nat :=
  if creditError a.input = 0#64 then 124 else 180

theorem decision (e : Loaded load a) (k : Assessed a s 116)
    (h : CheckedLimits a.input (bytes a s)) :
    ∃ t, Runs a (decisionLog (buffers a)) s t ∧ Assessed a t (afterCredit a) ∧
      bytes a t = bytes a s := by
  have g := e.geometry
  have c := k.base
  have fit := subvalid g.answer g.answerWords.1
  have val := h.code
  have p := c.atPC e k.pc
  have outreg : reg s .x20 = a.b.output := by
    have h : s.regs.get? .x20 = some a.b.output := k.output
    simp [reg,h]
  have step := one_load8 e p (by decide) (src := 20) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ k.output 0 rfl a.b.output (BitVec.add_zero _)
    ⟨.inr (.inr rfl),g.outputAlign,.inr (.inr (.inr (.inl g.answerWords.1)))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at step
  rw [mappedWord (a := a) (s := s) fit rfl,val] at step
  let u := regStep load.actualEntry 116 s 5 (creditError a.input)
  have atU : At (a := a) load u 120 := step.2
  have code : HasWord u 5 (creditError a.input) := word_set (validReg _ (by decide)) _
  have br := one_branch e atU (by decide) (lhs := 5) (rhs := 0) (target := 180)
    .ne 60 _ 0 (.inr (validReg _ (by decide))) (.inl rfl) code rfl rfl (pc_relative _ _ rfl) (by decide)
  by_cases hit : creditError a.input = 0#64
  · have cmp : Quic.HeapFree.RISCV64.Condition.holds .ne (creditError a.input) 0 = false := by
      simp [Quic.HeapFree.RISCV64.Condition.holds,hit]
    simp only [cmp,Bool.false_eq_true,if_true,if_false] at br
    let v := skipStep load.actualEntry 120 u
    have atV : At (a := a) load v 124 := br.2
    refine ⟨v,?_,⟨⟨c.frame.mem atV.frame rfl,fun _ _ => rfl,c.spill,
      skip_keeps (c.sp.regKeep (by decide)) (by decide) (by decide)⟩,?_,skip_keeps (k.status.regKeep (by decide)) (by decide) (by decide),
      skip_keeps (k.state.regKeep (by decide)) (by decide) (by decide),
      skip_keeps (k.output.regKeep (by decide)) (by decide) (by decide),
      skip_keeps (k.inputAddr.regKeep (by decide)) (by decide) (by decide),
      skip_keeps (k.payload.regKeep (by decide)) (by decide) (by decide),
      skip_keeps (k.offset.regKeep (by decide)) (by decide) (by decide),
      skip_keeps (k.stop.regKeep (by decide)) (by decide) (by decide),
      skip_keeps (k.slot.regKeep (by decide)) (by decide) (by decide),
      skip_keeps (k.ptr.regKeep (by decide)) (by decide) (by decide)⟩,rfl⟩
    · have run := step.1.append br.1
      simp only [observe,e.width,List.cons_append,List.nil_append,outreg,
        show a.b.output + 0 = a.b.output by bv_omega] at run
      unfold decisionLog
      rw [e.entry]
      exact run
    · rw [e.entry,afterCredit,if_pos hit]
      exact atV.pc
  · have cmp : Quic.HeapFree.RISCV64.Condition.holds .ne (creditError a.input) 0 = true := by
      simp [Quic.HeapFree.RISCV64.Condition.holds,hit]
    simp only [cmp,Bool.false_eq_true,if_true,if_false] at br
    let v := jumpStep load.actualEntry 120 u (address load.actualEntry 180)
    have atV : At (a := a) load v 180 := br.2
    refine ⟨v,?_,⟨⟨c.frame.mem atV.frame rfl,fun _ _ => rfl,c.spill,
      jump_keeps (c.sp.regKeep (by decide)) (by decide) (by decide)⟩,?_,jump_keeps (k.status.regKeep (by decide)) (by decide) (by decide),
      jump_keeps (k.state.regKeep (by decide)) (by decide) (by decide),
      jump_keeps (k.output.regKeep (by decide)) (by decide) (by decide),
      jump_keeps (k.inputAddr.regKeep (by decide)) (by decide) (by decide),
      jump_keeps (k.payload.regKeep (by decide)) (by decide) (by decide),
      jump_keeps (k.offset.regKeep (by decide)) (by decide) (by decide),
      jump_keeps (k.stop.regKeep (by decide)) (by decide) (by decide),
      jump_keeps (k.slot.regKeep (by decide)) (by decide) (by decide),
      jump_keeps (k.ptr.regKeep (by decide)) (by decide) (by decide)⟩,rfl⟩
    · have run := step.1.append br.1
      simp only [observe,e.width,List.cons_append,List.nil_append,outreg,
        show a.b.output + 0 = a.b.output by bv_omega] at run
      unfold decisionLog
      rw [e.entry]
      exact run
    · rw [e.entry,afterCredit,if_neg hit]
      exact atV.pc

end Quic.OnStreamFrame.RISCV64
