import Proofs.QuicPeerStreamRISCV64Compare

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

def roleLog (p : Buffers) {m : Bytes} (r : Resources p m) : List Event :=
  [⟨p.entry + 80, 4, []⟩,
   ⟨p.entry + 82, 4, []⟩,
   ⟨p.entry + 86, 2, [(.read,connPtr r + 16,8)]⟩,
   ⟨p.entry + 88, 4, []⟩,
   ⟨p.entry + 92, 4, []⟩,
   ⟨p.entry + 96, 4, []⟩]

theorem role (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 80))
    (status : HasWord s 10 (0)) (id : HasWord s 18 (BitVec.ofNat 64 a.input.id.val)) :
    ∃ t, Runs a (roleLog (buffers a) a.input) s t ∧ Shifted a (original a) t ∧
      bytes a t = bytes a s ∧
      t.regs.get? .PC = some (address (buffers a).entry (if BitVec.ofNat 64 (initiator a.input) ≠ BitVec.ofNat 64 (param a.input 16) then 114 else 100)) ∧
      HasWord t 10 (0) ∧
      HasWord t 13 (0) ∧
      HasWord t 18 (BitVec.ofNat 64 a.input.id.val) ∧
      HasWord t 19 (BitVec.ofNat 64 (ordinal a.input)) := by
  have cell : Field a.b (bytes a s) (connPtr a.input + 16) (BitVec.ofNat 64 (param a.input 16)) :=
    c.view.paramField e.geometry a.input (d := 16) (by decide) (by decide)
  have p32 := c.atPC e (off := 80) pc
  have r32 := one_addi e p32 (by decide) (src := 0) (dst := 13)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 rfl 0 rfl
  let u33 := regStep load.actualEntry 80 s 13 (0)
  have p33 : At (a := a) load u33 82 := r32.2
  have v33 : HasWord u33 13 (0) := word_set (validReg _ (by decide)) _
  have r33 := one_andi e p33 (by decide) (src := 18) (dst := 14)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (id.regKeep (by decide)) 1 rfl
  let u34 := regStep load.actualEntry 82 u33 14 (BitVec.ofNat 64 a.input.id.val &&& 1)
  have p34 : At (a := a) load u34 86 := r33.2
  have v34 : HasWord u34 14 (BitVec.ofNat 64 a.input.id.val &&& 1) := word_set (validReg _ (by decide)) _
  have ptr : HasWord u34 9 (connPtr a.input) := ((c.conn.regKeep (by decide)).regKeep (by decide))
  have addr : reg u34 .x9 = connPtr a.input := by
    have h : u34.regs.get? .x9 = some (connPtr a.input) := ptr
    simp [reg,h]
  have r34 := one_load8 e p34 (by decide) (src := 9) (dst := 15)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr 16 rfl (connPtr a.input+16) rfl
    ⟨.inr (.inr rfl),cell.aligned,.inr (.inl cell.insideState)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r34
  rw [mappedWord (a := a) (s := u34) cell.fit (show bytes a u34 = bytes a s from rfl),cell.read] at r34
  let u35 := regStep load.actualEntry 86 u34 15 (BitVec.ofNat 64 (param a.input 16))
  have p35 : At (a := a) load u35 88 := r34.2
  have v35 : HasWord u35 15 (BitVec.ofNat 64 (param a.input 16)) := word_set (validReg _ (by decide)) _
  have r35 := one_srli e p35 (by decide) (src := 18) (dst := 19)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ (((id.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) 2 rfl
  let u36 := regStep load.actualEntry 88 u35 19 (BitVec.ofNat 64 a.input.id.val >>> 2)
  have p36 : At (a := a) load u36 92 := r35.2
  have v36 : HasWord u36 19 (BitVec.ofNat 64 a.input.id.val >>> 2) := word_set (validReg _ (by decide)) _
  have r36 := one_addi e p36 (by decide) (src := 9) (dst := 9)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ ((ptr.regKeep (by decide)).regKeep (by decide)) 2040 rfl
  let u37 := regStep load.actualEntry 92 u36 9 (connPtr a.input + 2040)
  have p37 : At (a := a) load u37 96 := r36.2
  have v37 : HasWord u37 9 (connPtr a.input + 2040) := word_set (validReg _ (by decide)) _
  rw [initiator_eq] at v34
  rw [ordinal_eq] at v36
  have br := one_branch e p37 (by decide) (lhs := 14) (rhs := 15) (target := 114)
    .ne 18 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (((v34.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) ((v35.regKeep (by decide)).regKeep (by decide)) rfl
    (pc_relative _ _ rfl) (by decide)
  by_cases h : BitVec.ofNat 64 (initiator a.input) ≠ BitVec.ofNat 64 (param a.input 16)
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_pos h,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := jumpStep load.actualEntry 96 u37 (address load.actualEntry 114)
    have atV : At (a := a) load v 114 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      jump_keeps (((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),jump_keeps (((((c.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),jump_keeps (((((c.output.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),jump_keeps v37 (by decide) (by decide),c.owner⟩,rfl,?_,
      jump_keeps (((((status.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),jump_keeps ((((v33.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),jump_keeps (((((id.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),jump_keeps (v36.regKeep (by decide)) (by decide) (by decide)⟩
    · have run := ((((r32.1.append r33.1).append r34.1).append r35.1).append r36.1).append t.1
      simp only [observe,e.width,List.cons_append,List.nil_append,addr] at run
      unfold roleLog
      rw [e.entry]
      exact run
    · rw [e.entry,if_pos h]
      exact atV.pc
  · have t := br
    simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq,if_pos h,h,decide_true,decide_false,Bool.false_eq_true,if_true,if_false] at t
    let v := skipStep load.actualEntry 96 u37
    have atV : At (a := a) load v 100 := t.2
    refine ⟨v,?_,⟨c.frame.mem atV.frame rfl,c.view,c.spill,
      skip_keeps (((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),skip_keeps (((((c.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),skip_keeps (((((c.output.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),skip_keeps v37 (by decide) (by decide),c.owner⟩,rfl,?_,
      skip_keeps (((((status.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),skip_keeps ((((v33.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),skip_keeps (((((id.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),skip_keeps (v36.regKeep (by decide)) (by decide) (by decide)⟩
    · have run := ((((r32.1.append r33.1).append r34.1).append r35.1).append r36.1).append t.1
      simp only [observe,e.width,List.cons_append,List.nil_append,addr] at run
      unfold roleLog
      rw [e.entry]
      exact run
    · rw [e.entry,if_neg h]
      exact atV.pc

end Quic.PeerStream.RISCV64
