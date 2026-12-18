import Proofs.QuicOnStreamWriteRISCV64Branch

noncomputable section
namespace Quic.OnStreamWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def countLog (p : Buffers) : List Event :=
  [⟨p.entry + 64, 4, [(.read,p.event + 24,8)]⟩,
   ⟨p.entry + 68, 4, []⟩]

theorem count_test (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 64)) (ptr : HasWord s 18 (streamPtr a.b a.x))
    {n : Address} (correct : n = BitVec.ofNat 64 a.x.count) :
    ∃ t, Runs a (countLog a.b) s t ∧ Control a (original a) t ∧ t.mem = s.mem ∧
      t.regs.get? .PC = some (address (buffers a).entry (if n = 0 then 216 else 72)) ∧
      HasWord t 18 (streamPtr a.b a.x) ∧ HasWord t 22 (n) := by
  obtain ⟨hit,align,read⟩ := (c.view.transfer e.geometry e.input).count e.geometry
  rw [← correct] at read
  have fit := subvalid e.geometry.event hit
  have p25 := c.atPC e (off := 64) pc
  have r25 := one_load8 e p25 (by decide) (src := 21) (dst := 22)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ c.event 24 rfl (a.b.event + 24) rfl
    ⟨.inr (.inr rfl),align,(.inl hit)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r25
  rw [mappedWord (a := a) (s := s) fit (show bytes a s = bytes a s from rfl),read] at r25
  let u26 := regStep load.actualEntry 64 s 22 (n)
  have p26 : At (a := a) load u26 68 := r25.2
  have v26 : HasWord u26 22 (n) := word_set (validReg _ (by decide)) _
  have br := one_branch e p26 (by decide) (lhs := 22) (rhs := 0) (target := 216)
    .eq 148 _ 0 (.inr (validReg _ (by decide))) (.inl rfl) v26 rfl rfl (pc_relative _ _ rfl) (by decide)
  have ev : reg s .x21 = a.b.event := by
    have event : s.regs.get? .x21 = some a.b.event := c.event
    simp [reg,event]
  unfold countLog
  by_cases h : n = 0
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_pos h,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := jumpStep load.actualEntry 68 u26 (address load.actualEntry 216)
    have atV : At (a := a) load v 216 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      jump_keeps (c.sp.regKeep (by decide)) (by decide) (by decide),
      jump_keeps (c.state.regKeep (by decide)) (by decide) (by decide),
      jump_keeps (c.event.regKeep (by decide)) (by decide) (by decide)⟩,rfl,?_,
      jump_keeps (ptr.regKeep (by decide)) (by decide) (by decide),jump_keeps v26 (by decide) (by decide)⟩
    · have run := r25.1.append t.1
      simp only [observe,e.width,List.cons_append,List.nil_append,ev] at run
      rw [e.entry]
      exact run
    · rw [e.entry,if_pos h]
      exact atV.pc
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_pos h,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := skipStep load.actualEntry 68 u26
    have atV : At (a := a) load v 72 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      skip_keeps (c.sp.regKeep (by decide)) (by decide) (by decide),
      skip_keeps (c.state.regKeep (by decide)) (by decide) (by decide),
      skip_keeps (c.event.regKeep (by decide)) (by decide) (by decide)⟩,rfl,?_,
      skip_keeps (ptr.regKeep (by decide)) (by decide) (by decide),skip_keeps v26 (by decide) (by decide)⟩
    · have run := r25.1.append t.1
      simp only [observe,e.width,List.cons_append,List.nil_append,ev] at run
      rw [e.entry]
      exact run
    · rw [e.entry,if_neg h]
      exact atV.pc

end Quic.OnStreamWrite.RISCV64
