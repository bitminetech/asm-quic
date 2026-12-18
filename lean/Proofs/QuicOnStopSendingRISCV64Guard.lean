import Proofs.QuicOnStopSendingRISCV64Bits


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

def guardLog (p : Buffers) (loc : Address) : List Event :=
  [⟨p.entry + 40, 4, []⟩,
   ⟨p.entry + 42, 4, [(.read,loc,8)]⟩,
   ⟨p.entry + 46, 2, []⟩,
   ⟨p.entry + 48, 4, []⟩,
   ⟨p.entry + 50, 2, []⟩,
   ⟨p.entry + 52, 4, []⟩,
   ⟨p.entry + 56, 4, []⟩]

theorem guard (e : Loaded load a) (h : Resolved a s)
    (k : Tested a s 40) (nz : (resolved a.input).offset ≠ 0) :
    ∃ t, Runs a (guardLog a.b (location a.input 48)) s t ∧
      Guarded a t (afterGuard a) ∧ bytes a t = bytes a s := by
  have c := k.base
  have pc := k.pc
  have f := field a.input e.geometry nz 48 (by decide) (by decide)
  have read := readFlags a.input f (mem := bytes a s) h.arena
  have fit := f.fit
  have hit := f.scope
  have align := f.aligned
  have p17 := c.atPC e pc
  have r17 := one_add e p17 (by decide) (lhs := 11) (rhs := 9) (dst := 11)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ k.slot k.state rfl
  let u18 := regStep load.actualEntry 40 s 11 (selected a.input + a.b.state)
  have p18 : At (a := a) load u18 42 := r17.2
  have v18 : HasWord u18 11 (selected a.input + a.b.state) := word_set (validReg _ (by decide)) _
  have ptr : HasWord u18 11 (pointer a.input) := by
    unfold pointer; rw [BitVec.add_comm]; exact v18
  have r18 := one_load8 e p18 (by decide) (src := 11) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr 48 rfl (location a.input 48) rfl
    ⟨.inr (.inr rfl),align,(.inr (.inl hit))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r18
  rw [mappedWord (a := a) (s := u18) fit (show bytes a u18 = bytes a s from rfl),read] at r18
  let u19 := regStep load.actualEntry 42 u18 5 (flags a.input)
  have p19 : At (a := a) load u19 46 := r18.2
  have v19 : HasWord u19 5 (flags a.input) := word_set (validReg _ (by decide)) _
  have r19 := one_add e p19 (by decide) (lhs := 0) (rhs := 5) (dst := 6)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 _ rfl v19 rfl
  let u20 := regStep load.actualEntry 46 u19 6 (0 + flags a.input)
  have p20 : At (a := a) load u20 48 := r19.2
  have v20 : HasWord u20 6 (0 + flags a.input) := word_set (validReg _ (by decide)) _
  have r20 := one_addi e p20 (by decide) (src := 0) (dst := 31)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u21 := regStep load.actualEntry 48 u20 31 (1)
  have p21 : At (a := a) load u21 50 := r20.2
  have v21 : HasWord u21 31 (1) := word_set (validReg _ (by decide)) _
  have r21 := one_slli e p21 (by decide) (src := 31) (dst := 31)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ v21 11 rfl
  let u22 := regStep load.actualEntry 50 u21 31 (2048)
  have p22 : At (a := a) load u22 52 := r21.2
  have v22 : HasWord u22 31 (2048) := word_set (validReg _ (by decide)) _
  have r22 := one_and e p22 (by decide) (lhs := 6) (rhs := 31) (dst := 6)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ ((v20.regKeep (by decide)).regKeep (by decide)) v22 rfl
  let u23 := regStep load.actualEntry 52 u22 6 ((0 + flags a.input) &&& 2048)
  have p23 : At (a := a) load u23 56 := r22.2
  have v23 : HasWord u23 6 ((0 + flags a.input) &&& 2048) := word_set (validReg _ (by decide)) _
  have br := one_branch e p23 (by decide) (lhs := 6) (rhs := 0) (target := 106)
    .ne 50 _ 0 (.inr (validReg _ (by decide))) (.inl rfl) v23 rfl rfl (pc_relative _ _ rfl) (by decide)
  have cmp : Quic.HeapFree.RISCV64.Condition.holds .ne ((0 + flags a.input) &&& 2048) 0 =
      already a.input := by
    have zero : flags a.input &&& 2048 = 0#64 ↔ already a.input = false := test_reset a.input
    simp [Quic.HeapFree.RISCV64.Condition.holds]
    generalize flags a.input &&& 2048#64 = x at zero ⊢
    generalize already a.input = y at zero ⊢
    cases y <;> simp_all only [Bool.true_eq_false,iff_false,iff_true] <;> simp_all
  have addr := reg11 ptr
  by_cases z : already a.input = true
  · have step := br
    simp only [cmp,if_pos z] at step
    let v := jumpStep load.actualEntry 56 u23 (address load.actualEntry 106)
    have atV : At (a := a) load v 106 := step.2
    refine ⟨v,?_,⟨⟨c.frame.mem atV.frame rfl,fun _ _ => rfl,c.spill,
      jump_keeps ((((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)⟩,?_,
      jump_keeps ((((((k.status.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      jump_keeps ((((((k.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      jump_keeps ((((((k.output.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      jump_keeps ((((((k.errorCode.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      jump_keeps (((((ptr.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      jump_keeps ((((v19.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)⟩,rfl⟩
    · have run := (((((r17.1.append r18.1).append r19.1).append r20.1).append r21.1).append r22.1).append step.1
      have log : guardLog a.b (location a.input 48) =
          [observe (address load.actualEntry 40) 40 s,
           observe (address load.actualEntry 42) 42 u18,
           observe (address load.actualEntry 46) 46 u19,
           observe (address load.actualEntry 48) 48 u20,
           observe (address load.actualEntry 50) 50 u21,
           observe (address load.actualEntry 52) 52 u22,
           observe (address load.actualEntry 56) 56 u23] := by
        simp only [guardLog,observe,e.width,addr,e.located.entry]
        rfl
      rw [log]; exact run
    · rw [e.entry,afterGuard,if_pos z]
      exact atV.pc
  · have step := br
    simp only [cmp,if_neg z] at step
    let v := skipStep load.actualEntry 56 u23
    have atV : At (a := a) load v 60 := step.2
    refine ⟨v,?_,⟨⟨c.frame.mem atV.frame rfl,fun _ _ => rfl,c.spill,
      skip_keeps ((((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)⟩,?_,
      skip_keeps ((((((k.status.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      skip_keeps ((((((k.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      skip_keeps ((((((k.output.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      skip_keeps ((((((k.errorCode.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      skip_keeps (((((ptr.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      skip_keeps ((((v19.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)⟩,rfl⟩
    · have run := (((((r17.1.append r18.1).append r19.1).append r20.1).append r21.1).append r22.1).append step.1
      have log : guardLog a.b (location a.input 48) =
          [observe (address load.actualEntry 40) 40 s,
           observe (address load.actualEntry 42) 42 u18,
           observe (address load.actualEntry 46) 46 u19,
           observe (address load.actualEntry 48) 48 u20,
           observe (address load.actualEntry 50) 50 u21,
           observe (address load.actualEntry 52) 52 u22,
           observe (address load.actualEntry 56) 56 u23] := by
        simp only [guardLog,observe,e.width,addr,e.located.entry]
        rfl
      rw [log]; exact run
    · rw [e.entry,afterGuard,if_neg z]
      exact atV.pc

end Quic.OnStopSending.RISCV64
