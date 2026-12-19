import Proofs.QuicAckFrameRISCV64Core

noncomputable section
namespace Quic.AckFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}
def testLog (b : Buffers) : List Event :=
  [⟨b.entry + 22,fetchWidth (address b.entry 22) 22,[]⟩,
   ⟨b.entry + 24,fetchWidth (address b.entry 24) 24,[]⟩,
   ⟨b.entry + 26,fetchWidth (address b.entry 26) 26,[]⟩,
   ⟨b.entry + 30,fetchWidth (address b.entry 30) 30,[]⟩,
   ⟨b.entry + 32,fetchWidth (address b.entry 32) 32,[(.read,b.request,8)]⟩,
   ⟨b.entry + 36,fetchWidth (address b.entry 36) 36,[]⟩,
   ⟨b.entry + 40,fetchWidth (address b.entry 40) 40,[]⟩,
   ⟨b.entry + 44,fetchWidth (address b.entry 44) 44,[]⟩]

structure Tested (a : Invocation) (x : Input) (s : RAMMachine) : Prop where
  core : Core a s
  view : SamePacket a.b (original a) (bytes a s)
  slot : HasWord s 19 (rangeAt a.b 0)
  space : HasWord s 10 a.b.space
  start : HasWord s 5 (BitVec.ofNat 64 x.start)
  roomEq : HasWord s 6 (BitVec.ofNat 64 (room x))
  flag : HasWord s 7 40


theorem test (e : Loaded l a) (h : Inputs a.b (original a) x) (q : Pushed a s 10 22) :
    ∃ t, Runs a (testLog a.b) s t ∧ At (a := a) l t 48 ∧ Tested a x t := by
  have p11 : At (a := a) l s 22 := ⟨by rw [← e.located.entry]; exact q.pc,q.frame.1⟩
  have state : HasWord s 12 a.b.state := (q.kept .x12 (by decide) (by decide) (by decide)).trans e.state
  have request : HasWord s 11 a.b.request := (q.kept .x11 (by decide) (by decide) (by decide)).trans e.request
  have space : HasWord s 10 a.b.space := (q.kept .x10 (by decide) (by decide) (by decide)).trans e.space
  have answer : HasWord s 13 a.b.answer := (q.kept .x13 (by decide) (by decide) (by decide)).trans e.answer
  have w := h.startWord e.geometry q.frame.2
  obtain ⟨r11,p12⟩ := one_add e p11 (by decide) (lhs := 0) (rhs := 12) (dst := 9)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0 _ rfl state rfl
  rw [show (0 : Address) + (a.b.state) = a.b.state from BitVec.zero_add _] at r11 p12
  let u12 := regStep l.actualEntry 22 s 9 (a.b.state)
  change At (a := a) l u12 24 at p12
  have w11 : HasWord u12 9 (a.b.state) := word_set (validReg _ (by decide)) _
  have m12 : bytes a u12 = bytes a s := moveMem a s _ _ _ _
  obtain ⟨r12,p13⟩ := one_add e p12 (by decide) (lhs := 0) (rhs := 11) (dst := 18)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0 _ rfl (request.regKeep (by decide)) rfl
  rw [show (0 : Address) + (a.b.request) = a.b.request from BitVec.zero_add _] at r12 p13
  let u13 := regStep l.actualEntry 24 u12 18 (a.b.request)
  change At (a := a) l u13 26 at p13
  have w12 : HasWord u13 18 (a.b.request) := word_set (validReg _ (by decide)) _
  have m13 : bytes a u13 = bytes a s := (moveMem a u12 _ _ _ _).trans m12
  obtain ⟨r13,p14⟩ := one_addi e p13 (by decide) (src := 10) (dst := 19)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ ((space.regKeep (by decide)).regKeep (by decide)) (80) rfl
  let u14 := regStep l.actualEntry 26 u13 19 (rangeAt a.b 0)
  change At (a := a) l u14 30 at p14
  have w13 : HasWord u14 19 (rangeAt a.b 0) := word_set (validReg _ (by decide)) _
  have m14 : bytes a u14 = bytes a s := (moveMem a u13 _ _ _ _).trans m13
  obtain ⟨r14,p15⟩ := one_add e p14 (by decide) (lhs := 0) (rhs := 13) (dst := 20)
    (.inl rfl) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0 _ rfl (((answer.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) rfl
  rw [show (0 : Address) + (a.b.answer) = a.b.answer from BitVec.zero_add _] at r14 p15
  let u15 := regStep l.actualEntry 30 u14 20 (a.b.answer)
  change At (a := a) l u15 32 at p15
  have w14 : HasWord u15 20 (a.b.answer) := word_set (validReg _ (by decide)) _
  have m15 : bytes a u15 = bytes a s := (moveMem a u14 _ _ _ _).trans m14
  obtain ⟨r15,p16⟩ := one_load8 e p15 (by decide) (src := 11) (dst := 5)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ ((((request.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)) (0) rfl (a.b.request + 0) rfl
    ⟨by decide,w.align,w.scope⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  have load15 := (mappedWord w.fit m15).trans w.value
  rw [load15] at r15 p16
  let u16 := regStep l.actualEntry 32 u15 5 (BitVec.ofNat 64 x.start)
  change At (a := a) l u16 36 at p16
  have w15 : HasWord u16 5 (BitVec.ofNat 64 x.start) := word_set (validReg _ (by decide)) _
  have m16 : bytes a u16 = bytes a s := (moveMem a u15 _ _ _ _).trans m15
  obtain ⟨r16,p17⟩ := one_addi e p16 (by decide) (src := 0) (dst := 6)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (1184) rfl
  let u17 := regStep l.actualEntry 36 u16 6 (1184)
  change At (a := a) l u17 40 at p17
  have w16 : HasWord u17 6 (1184) := word_set (validReg _ (by decide)) _
  have m17 : bytes a u17 = bytes a s := (moveMem a u16 _ _ _ _).trans m16
  obtain ⟨r17,p18⟩ := one_sub e p17 (by decide) (lhs := 6) (rhs := 5) (dst := 6)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    _ _ w16 (w15.regKeep (by decide)) rfl
  rw [roomValue h.valid] at r17 p18
  let u18 := regStep l.actualEntry 40 u17 6 (BitVec.ofNat 64 (room x))
  change At (a := a) l u18 44 at p18
  have w17 : HasWord u18 6 (BitVec.ofNat 64 (room x)) := word_set (validReg _ (by decide)) _
  have m18 : bytes a u18 = bytes a s := (moveMem a u17 _ _ _ _).trans m17
  obtain ⟨r18,p19⟩ := one_addi e p18 (by decide) (src := 0) (dst := 7)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl (40) rfl
  let u19 := regStep l.actualEntry 44 u18 7 (40)
  change At (a := a) l u19 48 at p19
  have w18 : HasWord u19 7 (40) := word_set (validReg _ (by decide)) _
  have m19 : bytes a u19 = bytes a s := (moveMem a u18 _ _ _ _).trans m18
  have see15 : reg u15 .x11 = a.b.request := by
    have eq : u15.regs.get? .x11 = some (a.b.request) := ((((request.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide))
    simp [reg,eq]
  have run := r11.append (r12.append (r13.append (r14.append (r15.append (r16.append (r17.append (r18)))))))
  simp only [observe,see15,address] at run
  refine ⟨u19,?_,p19,⟨?_,?_,((((((((q.sp.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),
    (((((((w11.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),((((((w12.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),((((w14.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide))⟩,?_,
    (((((w13.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),((((((((space.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),
    (((w15.regKeep (by decide)).regKeep (by decide)).regKeep (by decide)),(w17.regKeep (by decide)),w18⟩
  · rw [testLog,e.located.entry]
    exact run
  · rw [m19]
    exact fun j hj => q.saving.words j (Nat.zero_le _) hj
  · rw [m19]
    exact q.frame.2
  · rw [m19]
    exact q.saving.view

end Quic.AckFrame.RISCV64
