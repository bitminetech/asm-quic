import Proofs.QuicPeerStreamRISCV64Multiply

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

variable {m : Bytes} {i : Nat}

def lastSlotLog (p : Buffers) {orig : Bytes} (r : Resources p orig) : List Event :=
  [⟨p.entry + 164, 4, [(.read,connPtr r + 2184,8)]⟩,
   ⟨p.entry + 166, 4, []⟩,
   ⟨p.entry + 170, 4, []⟩,
   ⟨p.entry + 174, 4, [(.read,p.state + 928,8)]⟩,
   ⟨p.entry + 178, 2, []⟩,
   ⟨p.entry + 180, 4, []⟩]

theorem lastSlot (e : Loaded load a) (c : Shifted a m s)
    (pc : s.regs.get? .PC = some (address (buffers a).entry 164)) (zero : HasWord s 10 0)
    {y : Bytes} {xs : List Nat} (same : Agree a.b.extent (view m a.b.state) y)
    (dir : Directory a.input.layout a.b.extent y (i :: xs)) :
    ∃ t, Runs a (lastSlotLog (buffers a) a.input) s t ∧
      Publish a m t 0 (BitVec.ofNat 64 (a.input.layout.base.slot i)) := by
  obtain ⟨root,table⟩ := lastFields a.input e.geometry c.view same dir
  have p60 := c.atPC e (off := 164) pc
  have ptr : HasWord s 9 (connPtr a.input + 2040) := c.conn
  have pos : connPtr a.input + 2040 + 144 = connPtr a.input + 2184 := by bv_omega
  have r60 := one_load8 e p60 (by decide) (src := 9) (dst := 13)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ptr 144 rfl (connPtr a.input + 2184) pos
    ⟨.inr (.inr rfl),root.aligned,.inr (.inl root.insideState)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r60
  rw [mappedWord (a := a) (s := s) root.fit rfl,root.read] at r60
  let u61 := regStep load.actualEntry 164 s 13 (BitVec.ofNat 64 i)
  have p61 : At (a := a) load u61 166 := r60.2
  have v61 : HasWord u61 13 (BitVec.ofNat 64 i) := word_set (validReg _ (by decide)) _
  have r61 := one_addi e p61 (by decide) (src := 0) (dst := 14)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0#64 rfl 352 rfl
  let u62 := regStep load.actualEntry 166 u61 14 (352)
  have p62 : At (a := a) load u62 170 := r61.2
  have v62 : HasWord u62 14 (352) := word_set (validReg _ (by decide)) _
  have r62 := mulIndex e p62 _ (v61.regKeep (by decide)) v62
  let u63 := regStep load.actualEntry 170 u62 13 (BitVec.ofNat 64 i * 352)
  have p63 : At (a := a) load u63 174 := r62.2
  have v63 : HasWord u63 13 (BitVec.ofNat 64 i * 352) := word_set (validReg _ (by decide)) _
  have state : HasWord u63 22 a.b.state := (((c.state.regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
  have r63 := one_load8 e p63 (by decide) (src := 22) (dst := 14)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ state 928 rfl (a.b.state+928) rfl
    ⟨.inr (.inr rfl),table.aligned,.inr (.inl table.insideState)⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  dsimp only at r63
  rw [mappedWord (a := a) (s := u63) table.fit (show bytes a u63 = bytes a s from rfl),table.read] at r63
  let u64 := regStep load.actualEntry 174 u63 14 (BitVec.ofNat 64 a.input.layout.base.table)
  have p64 : At (a := a) load u64 178 := r63.2
  have v64 : HasWord u64 14 (BitVec.ofNat 64 a.input.layout.base.table) := word_set (validReg _ (by decide)) _
  have r64 := one_add e p64 (by decide) (lhs := 13) (rhs := 14) (dst := 13)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ _ (v63.regKeep (by decide)) v64 rfl
  let u65 := regStep load.actualEntry 178 u64 13 (BitVec.ofNat 64 i * 352 + BitVec.ofNat 64 a.input.layout.base.table)
  have p65 : At (a := a) load u65 180 := r64.2
  have v65 : HasWord u65 13 (BitVec.ofNat 64 i * 352 + BitVec.ofNat 64 a.input.layout.base.table) := word_set (validReg _ (by decide)) _
  rw [BitVec.add_comm,slotEq] at v65
  have r65 := one_jal e p65 (by decide) (dest := 186)
    6 rfl (pc_relative _ _ rfl) (by decide)
  let t := jumpStep load.actualEntry 180 u65 (address load.actualEntry 186)
  have p : At (a := a) load t 186 := r65.2
  refine ⟨t,?_,⟨c.frame.mem p.frame rfl,c.view,c.spill,jump_keeps (((((c.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide)⟩,
    jump_keeps (((((c.output.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),?_,jump_keeps (((((zero.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (by decide) (by decide),jump_keeps v65 (by decide) (by decide)⟩
  · have run := (((((r60.1.append r61.1).append r62.1).append r63.1).append r64.1).append r65.1)
    have x : s.regs.get? .x9 = some (connPtr a.input + 2040) := ptr
    have y : u63.regs.get? .x22 = some a.b.state := state
    have first : reg s .x9 = connPtr a.input + 2040 := by simp [reg,x]
    have second : reg u63 .x22 = a.b.state := by simp [reg,y]
    simp only [observe,e.width,first,second,pos,List.cons_append,List.nil_append] at run
    unfold lastSlotLog
    rw [e.entry]; exact run
  · rw [e.entry]; exact p.pc

end Quic.PeerStream.RISCV64
