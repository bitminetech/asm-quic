import Proofs.QuicOnStreamFrameRISCV64Bits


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

def guardLog (p : Buffers) (loc : Address) : List Event :=
  [⟨p.entry + 74, 4, []⟩,
   ⟨p.entry + 78, 4, [(.read, loc, 8)]⟩,
   ⟨p.entry + 82, 4, []⟩,
   ⟨p.entry + 86, 4, []⟩]

theorem guard (e : Loaded load a) (h : Resolved a s)
    (k : Tested a s 74) (nz : (resolved a.input).offset ≠ 0) :
    ∃ t, Runs a (guardLog a.b (location a.input 48)) s t ∧
      Guarded a t (afterGuard a) ∧ bytes a t = bytes a s := by
  have c := k.base
  have pc := k.pc
  have f := field a.input e.geometry nz 48 (by decide) (by decide)
  have read := readFlags a.input f (mem := bytes a s) h.arena
  have fit := f.fit
  have hit := f.scope
  have align := f.aligned
  have p20 := c.atPC e pc
  have r20 := one_add e p20 (by decide) (lhs := 9) (rhs := 23) (dst := 24)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ k.state k.slot rfl
  let u21 := regStep load.actualEntry 74 s 24 (a.b.state + selected a.input)
  have p21 : At (a := a) load u21 78 := r20.2
  have v21 : HasWord u21 24 (a.b.state + selected a.input) := word_set (validReg _ (by decide)) _
  have ptr : HasWord u21 24 (pointer a.input) := v21
  have r21 := one_load8 e p21 (by decide) (src := 24) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr 48 rfl (location a.input 48) rfl
    ⟨.inr (.inr rfl),align,(.inr (.inl hit))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r21
  rw [mappedWord (a := a) (s := u21) fit (show bytes a u21 = bytes a s from rfl),read] at r21
  let u22 := regStep load.actualEntry 78 u21 5 (flags a.input)
  have p22 : At (a := a) load u22 82 := r21.2
  have v22 : HasWord u22 5 (flags a.input) := word_set (validReg _ (by decide)) _
  have r22 := one_andi e p22 (by decide) (src := 5) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ v22 256 rfl
  let u23 := regStep load.actualEntry 82 u22 5 (flags a.input &&& 256)
  have p23 : At (a := a) load u23 86 := r22.2
  have v23 : HasWord u23 5 (flags a.input &&& 256) := word_set (validReg _ (by decide)) _
  have br := one_branch e p23 (by decide) (lhs := 5) (rhs := 0) (target := 180)
    .ne 94 _ 0 (.inr (validReg _ (by decide))) (.inl rfl) v23 rfl rfl (pc_relative _ _ rfl) (by decide)
  have cmp : Quic.HeapFree.RISCV64.Condition.holds .ne (flags a.input &&& 256) 0 =
      already a.input := by
    have zero : flags a.input &&& 256 = 0#64 ↔ already a.input = false := test_done a.input
    simp [Quic.HeapFree.RISCV64.Condition.holds]
    generalize flags a.input &&& 256#64 = x at zero ⊢
    generalize already a.input = y at zero ⊢
    cases y <;> simp_all only [Bool.true_eq_false,iff_false,iff_true] <;> simp_all
  have addr : reg u21 .x24 = pointer a.input := by
    have h : u21.regs.get? .x24 = some (pointer a.input) := ptr
    simp [reg,h]
  by_cases z : already a.input = true
  · have step := br
    simp only [cmp,if_pos z] at step
    let v := jumpStep load.actualEntry 86 u23 (address load.actualEntry 180)
    have atV : At (a := a) load v 180 := step.2
    refine ⟨v,?_,⟨⟨c.frame.mem atV.frame rfl,fun _ _ => rfl,c.spill,
      jump_keeps (((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)⟩,?_,
      jump_keeps (((k.status.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      jump_keeps (((k.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      jump_keeps (((k.output.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      jump_keeps (((k.inputAddr.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      jump_keeps (((k.payload.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      jump_keeps (((k.offset.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      jump_keeps (((k.stop.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      jump_keeps (((k.slot.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      jump_keeps ((ptr.regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)⟩,rfl⟩
    · have run := ((r20.1.append r21.1).append r22.1).append step.1
      have log : guardLog a.b (location a.input 48) =
          [observe (address load.actualEntry 74) 74 s,
           observe (address load.actualEntry 78) 78 u21,
           observe (address load.actualEntry 82) 82 u22,
           observe (address load.actualEntry 86) 86 u23] := by
        simp only [guardLog,observe,e.width,addr,e.located.entry]
        rfl
      rw [log]; exact run
    · rw [e.entry,afterGuard,if_pos z]
      exact atV.pc
  · have step := br
    simp only [cmp,if_neg z] at step
    let v := skipStep load.actualEntry 86 u23
    have atV : At (a := a) load v 90 := step.2
    refine ⟨v,?_,⟨⟨c.frame.mem atV.frame rfl,fun _ _ => rfl,c.spill,
      skip_keeps (((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)⟩,?_,
      skip_keeps (((k.status.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      skip_keeps (((k.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      skip_keeps (((k.output.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      skip_keeps (((k.inputAddr.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      skip_keeps (((k.payload.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      skip_keeps (((k.offset.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      skip_keeps (((k.stop.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      skip_keeps (((k.slot.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),
      skip_keeps ((ptr.regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)⟩,rfl⟩
    · have run := ((r20.1.append r21.1).append r22.1).append step.1
      have log : guardLog a.b (location a.input 48) =
          [observe (address load.actualEntry 74) 74 s,
           observe (address load.actualEntry 78) 78 u21,
           observe (address load.actualEntry 82) 82 u22,
           observe (address load.actualEntry 86) 86 u23] := by
        simp only [guardLog,observe,e.width,addr,e.located.entry]
        rfl
      rw [log]; exact run
    · rw [e.entry,afterGuard,if_neg z]
      exact atV.pc

end Quic.OnStreamFrame.RISCV64
