import Proofs.QuicOnStopSendingRISCV64Store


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

def resetLog (p : Buffers) : List Event :=
  [⟨p.entry + 68, 4, []⟩,
   ⟨p.entry + 70, 2, []⟩,
   ⟨p.entry + 72, 4, []⟩,
   ⟨p.entry + 76, 4, []⟩,
   ⟨p.entry + 78, 2, []⟩,
   ⟨p.entry + 80, 4, []⟩,
   ⟨p.entry + 84, 4, []⟩]

def extraLog (p : Buffers) : List Event :=
  [⟨p.entry + 88, 4, []⟩]

def markLog (p : Buffers) (notified : Bool) :=
  resetLog p ++ (if notified then [] else extraLog p)

theorem mark (e : Loaded load a) (k : Guarded a s 68) :
    ∃ t, Runs a (markLog a.b (told a.input)) s t ∧
      Marked a t 92 ∧ bytes a t = bytes a s := by
  have c := k.base
  have pc := k.pc
  have p26 := c.atPC e (off := 68) pc
  have r26 := one_addi e p26 (by decide) (src := 0) (dst := 31)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 5 rfl
  let u27 := regStep load.actualEntry 68 s 31 (5)
  have p27 : At (a := a) load u27 70 := r26.2
  have v27 : HasWord u27 31 (5) := word_set (validReg _ (by decide)) _
  have r27 := one_slli e p27 (by decide) (src := 31) (dst := 31)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ v27 9 rfl
  let u28 := regStep load.actualEntry 70 u27 31 (2560)
  have p28 : At (a := a) load u28 72 := r27.2
  have v28 : HasWord u28 31 (2560) := word_set (validReg _ (by decide)) _
  have r28 := one_or e p28 (by decide) (lhs := 5) (rhs := 31) (dst := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ ((k.mask.regKeep (by decide)).regKeep (by decide)) v28 rfl
  let u29 := regStep load.actualEntry 72 u28 5 (flags a.input ||| 2560)
  have p29 : At (a := a) load u29 76 := r28.2
  have v29 : HasWord u29 5 (flags a.input ||| 2560) := word_set (validReg _ (by decide)) _
  have r29 := one_add e p29 (by decide) (lhs := 0) (rhs := 5) (dst := 6)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl v29 rfl
  let u30 := regStep load.actualEntry 76 u29 6 (0 + (flags a.input ||| 2560))
  have p30 : At (a := a) load u30 78 := r29.2
  have v30 : HasWord u30 6 (0 + (flags a.input ||| 2560)) := word_set (validReg _ (by decide)) _
  have r30 := one_lui e p30
  let u31 := regStep load.actualEntry 78 u30 31 (16384)
  have p31 : At (a := a) load u31 80 := r30.2
  have v31 : HasWord u31 31 (16384) := word_set (validReg _ (by decide)) _
  have r31 := one_and e p31 (by decide) (lhs := 6) (rhs := 31) (dst := 6)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ (v30.regKeep (by decide)) v31 rfl
  let u32 := regStep load.actualEntry 80 u31 6 ((0 + (flags a.input ||| 2560)) &&& 16384)
  have p32 : At (a := a) load u32 84 := r31.2
  have v32 : HasWord u32 6 ((0 + (flags a.input ||| 2560)) &&& 16384) := word_set (validReg _ (by decide)) _
  have br := one_branch e p32 (by decide) (lhs := 6) (rhs := 0) (target := 92)
    .ne 8 _ 0 (.inr (validReg _ (by decide))) (.inl rfl) v32 rfl rfl (pc_relative _ _ rfl) (by decide)
  have bit : Quic.HeapFree.RISCV64.Condition.holds .ne
      ((0 + (flags a.input ||| 2560)) &&& 16384) 0 = told a.input := by
    simp [Quic.HeapFree.RISCV64.Condition.holds]
    have zero : (flags a.input ||| 2560) &&& 16384#64 = 0#64 ↔ told a.input = false := test_told a.input
    generalize (flags a.input ||| 2560) &&& 16384#64 = x at zero ⊢
    generalize told a.input = y at zero ⊢
    cases y <;> simp_all only [Bool.true_eq_false,iff_false,iff_true] <;> simp_all
  by_cases z : told a.input = true
  · have step := br
    simp only [bit,if_pos z] at step
    let v := jumpStep load.actualEntry 84 u32 (address load.actualEntry 92)
    have atV : At (a := a) load v 92 := step.2
    have mask : HasWord v 5 (flags a.input ||| 2560) := jump_keeps (((v29.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    refine ⟨v,?_,⟨⟨c.frame.mem atV.frame rfl,fun _ _ => rfl,c.spill,
      jump_keeps ((((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)⟩,?_,
      jump_keeps ((((((k.status.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      jump_keeps ((((((k.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      jump_keeps ((((((k.output.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      jump_keeps ((((((k.errorCode.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      jump_keeps ((((((k.ptr.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),?_⟩,rfl⟩
    · have run := ((((((r26.1.append r27.1).append r28.1).append r29.1).append r30.1).append r31.1).append step.1)
      have log : markLog a.b (told a.input) =
          [observe (address load.actualEntry 68) 68 s,
           observe (address load.actualEntry 70) 70 u27,
           observe (address load.actualEntry 72) 72 u28,
           observe (address load.actualEntry 76) 76 u29,
           observe (address load.actualEntry 78) 78 u30,
           observe (address load.actualEntry 80) 80 u31,
           observe (address load.actualEntry 84) 84 u32] := by
        simp only [markLog,if_pos z,resetLog,extraLog,observe,e.width,e.located.entry]
        rfl
      rw [log]; exact run
    · rw [e.entry]; exact atV.pc
    · change HasWord _ 5 (if told a.input then _ else _)
      rw [if_pos z]
      exact mask
  · have step := br
    simp only [bit,if_neg z] at step
    let v := skipStep load.actualEntry 84 u32
    have atV : At (a := a) load v 88 := step.2
    have mask : HasWord v 5 (flags a.input ||| 2560) := skip_keeps (((v29.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)
    have last := one_ori e atV (by decide) (src := 5) (dst := 5)
      (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ mask 8 rfl
    let w := regStep load.actualEntry 88 v 5 ((flags a.input ||| 2560) ||| 8)
    have atW : At (a := a) load w 92 := last.2
    have value : HasWord w 5 ((flags a.input ||| 2560) ||| 8) := word_set (validReg _ (by decide)) _
    refine ⟨w,?_,⟨⟨c.frame.mem atW.frame rfl,fun _ _ => rfl,c.spill,
      ((skip_keeps ((((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)).regKeep (by decide))⟩,?_,
      ((skip_keeps ((((((k.status.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)).regKeep (by decide)),
      ((skip_keeps ((((((k.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)).regKeep (by decide)),
      ((skip_keeps ((((((k.output.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)).regKeep (by decide)),
      ((skip_keeps ((((((k.errorCode.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)).regKeep (by decide)),
      ((skip_keeps ((((((k.ptr.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)).regKeep (by decide)),?_⟩,rfl⟩
    · have run := ((((((r26.1.append r27.1).append r28.1).append r29.1).append r30.1).append r31.1).append step.1).append last.1
      have log : markLog a.b (told a.input) =
          [observe (address load.actualEntry 68) 68 s,
           observe (address load.actualEntry 70) 70 u27,
           observe (address load.actualEntry 72) 72 u28,
           observe (address load.actualEntry 76) 76 u29,
           observe (address load.actualEntry 78) 78 u30,
           observe (address load.actualEntry 80) 80 u31,
           observe (address load.actualEntry 84) 84 u32,
           observe (address load.actualEntry 88) 88 v] := by
        simp only [markLog,if_neg z,resetLog,extraLog,observe,e.width,e.located.entry]
        rfl
      rw [log]; exact run
    · rw [e.entry]; exact atW.pc
    · change HasWord _ 5 (if told a.input then _ else _)
      rw [if_neg z]
      exact value

end Quic.OnStopSending.RISCV64
