import Proofs.QuicStreamNewRISCV64Request

noncomputable section
namespace Quic.StreamNew.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamNew.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

set_option maxHeartbeats 4500000
set_option maxRecDepth 48000
set_option linter.unusedSimpArgs false

def tableLog (p : Buffers) : List Event :=
  [⟨p.entry + 32, 4, [(.read, p.state + 928, 8)]⟩,
   ⟨p.entry + 36, 4, []⟩,
   ⟨p.entry + 40, 4, []⟩,
   ⟨p.entry + 42, 4, []⟩,
   ⟨p.entry + 46, 4, []⟩]

theorem reg25 {v : Address} (h : HasWord s 25 v) : reg s .x25 = v := by
  change s.regs.get? .x25 = some v at h
  simp [reg,h]

theorem reg5 {v : Address} (h : HasWord s 5 v) : reg s .x5 = v := by
  change s.regs.get? .x5 = some v at h
  simp [reg,h]

theorem reg8 {v : Address} (h : HasWord s 8 v) : reg s .x8 = v := by
  change s.regs.get? .x8 = some v at h
  simp [reg,h]

theorem read_table (e : Loaded load a) (c : Control a (original a) s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 32)) (req : HasWord s 8 ((buffers a).offset)) :
    ∃ t, Runs a (tableLog (buffers a)) s t ∧ Control a (original a) t ∧
      t.regs.get? .PC = some (address (buffers a).entry 50) ∧ HasWord t 8 ((buffers a).offset) ∧
      HasWord t 20 (ptr (buffers a) a.input.layout.base.table) ∧
      HasWord t 10 (ptr (buffers a) a.input.layout.base.table) ∧
      HasWord t 11 ((buffers a).state + 936) ∧
      HasWord t 5 (352) := by
  have fit : 928 + 8 ≤ (buffers a).extent := Nat.le_trans (by decide) (Resources.room (p := buffers a) a.input).metadata
  have hdr : readLE (original a) 928 8 = a.input.layout.base.table :=
    by exact (show Input a.input.layout (buffers a).extent (original a) (request a) a.input.members from a.input.input).header.streamTable
  have p16 := c.atPC e (off := 32) pc
  have read : mappedBytes (mapping a s) (ptr (buffers a) 928) 8 = BitVec.ofNat 64 a.input.layout.base.table := by
    rw [mappedWord (e.geometry.stateWord fit) (show bytes a s = bytes a s from rfl),
      c.view.read e.geometry fit,hdr]
  have r16 := one_load8 e p16 (by decide) (src := 25) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ c.state 928 rfl
    (ptr (buffers a) 928) rfl
    ⟨.inr rfl,e.geometry.stateAligned fit (by decide),.inl (e.geometry.state fit (by decide))⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r16
  rw [read] at r16
  let u17 := regStep load.actualEntry 32 s 5 (BitVec.ofNat 64 a.input.layout.base.table)
  have p17 : At (a := a) load u17 36 := r16.2
  have v17 : HasWord u17 5 (BitVec.ofNat 64 a.input.layout.base.table) := word_set (validReg _ (by decide)) _
  have st17 : HasWord u17 25 (buffers a).state := c.state.regKeep (by decide)
  have r17 := one_add e p17 (by decide) (lhs := 25) (rhs := 5) (dst := 20)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ st17 v17 rfl
  let u18 := regStep load.actualEntry 36 u17 20 (ptr (buffers a) a.input.layout.base.table)
  have p18 : At (a := a) load u18 40 := r17.2
  have v18 : HasWord u18 20 (ptr (buffers a) a.input.layout.base.table) := word_set (validReg _ (by decide)) _
  have r18 := one_add e p18 (by decide) (lhs := 0) (rhs := 20) (dst := 10)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 _ rfl v18 rfl
  dsimp only at r18
  rw [BitVec.zero_add] at r18
  let u19 := regStep load.actualEntry 40 u18 10 (ptr (buffers a) a.input.layout.base.table)
  have p19 : At (a := a) load u19 42 := r18.2
  have v19 : HasWord u19 10 (ptr (buffers a) a.input.layout.base.table) := word_set (validReg _ (by decide)) _
  have st19 : HasWord u19 25 (buffers a).state := ((st17.regKeep (by decide)).regKeep (by decide))
  have r19 := one_addi e p19 (by decide) (src := 25) (dst := 11)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ st19 936 rfl
  let u20 := regStep load.actualEntry 42 u19 11 ((buffers a).state + 936)
  have p20 : At (a := a) load u20 46 := r19.2
  have v20 : HasWord u20 11 ((buffers a).state + 936) := word_set (validReg _ (by decide)) _
  have r20 := one_addi e p20 (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 rfl 352 rfl
  let u21 := regStep load.actualEntry 46 u20 5 (352)
  have p21 : At (a := a) load u21 50 := r20.2
  have v21 : HasWord u21 5 (352) := word_set (validReg _ (by decide)) _
  have path := ((((r16.1.append r17.1).append r18.1).append r19.1).append r20.1)
  refine ⟨u21,?_,⟨c.frame.mem p21.frame rfl,c.view,c.spill,(((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),
    ((st19.regKeep (by decide)).regKeep (by decide))⟩,by rw [e.entry]; exact p21.pc,
    (((((req.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),(((v18.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),
    ((v19.regKeep (by decide)).regKeep (by decide)),v20.regKeep (by decide),v21⟩
  simp only [observe,e.width,reg25 c.state,List.cons_append,List.nil_append] at path
  rw [tableLog,e.entry]
  exact path

end Quic.StreamNew.RISCV64
