import Proofs.QuicDerTimeRISCV64Header

noncomputable section
namespace Quic.DerTime.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

structure Testing (a : Invocation) (s : RAMMachine) (off : Nat) : Prop where
  active : Live a s off
  pos : HasWord s 9 a.b.cursor
  tag : HasWord s 21 (BitVec.ofNat 64 a.input.tag.toNat)
  len : HasWord s 6 (BitVec.ofNat 64 a.input.content.length)

open Quic.HeapFree.RISCV64 (Condition)

def test23Log (b : Buffers) : List Event :=
  [⟨b.entry + 50,2,[]⟩,
   ⟨b.entry + 52,4,[]⟩]

theorem test23 (e : Loaded load a) (c : Testing a s 50) :
    ∃ t, Runs a (test23Log a.b) s t ∧ Testing a t (if a.input.tag = 23 then 72 else 56) := by
  have z : (BitVec.ofNat 64 a.input.tag.toNat = 23#64) ↔ a.input.tag = 23 := by
    skip
    rw [show ∀ u v : Address, u = v ↔ u.toNat = v.toNat from fun _ _ => ⟨congrArg _,BitVec.eq_of_toNat_eq⟩]
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := a.input.tag.toNat_lt; omega)]
    rw [←UInt8.toNat_inj]
    rfl
  have p : At (a := a) load s 50 :=
    ⟨by rw [←e.link.current];exact c.active.pc,c.active.frame.1⟩
  obtain ⟨r,m⟩ := one_addi e p (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0 rfl 23 rfl
  let u := regStep load.actualEntry 50 s 5 23
  change At (a := a) load u 52 at m
  have left : HasWord u 21 (BitVec.ofNat 64 a.input.tag.toNat) := c.tag.regKeep (by decide)
  have right : HasWord u 5 23#64 := word_set (validReg _ (by decide)) _
  obtain ⟨q,f⟩ := one_branch e m (by decide) (lhs := 21) (rhs := 5) (target := 72)
    .eq 20 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    left right rfl (pc_relative _ _ rfl) (by decide)
  simp only [Condition.holds,z,decide_eq_true_eq] at q f
  have path := r.append q
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (test23Log a.b) s (if a.input.tag = 23 then
      jumpStep load.actualEntry 52 u (address load.actualEntry 72) else skipStep load.actualEntry 52 u) := by
    unfold test23Log
    rw [e.link.current]
    exact path
  by_cases take : a.input.tag = 23
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    refine ⟨_,full,⟨?_,c.active.frame.mem f.frame rfl,?_,c.active.bank,?_⟩,?_,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact jump_keeps (c.active.stack.regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (c.active.out.regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (c.pos.regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (c.tag.regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (c.len.regKeep (by decide)) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    refine ⟨_,full,⟨?_,c.active.frame.mem f.frame rfl,?_,c.active.bank,?_⟩,?_,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact skip_keeps (c.active.stack.regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (c.active.out.regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (c.pos.regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (c.tag.regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (c.len.regKeep (by decide)) (by decide) (by decide)

def test24Log (b : Buffers) : List Event :=
  [⟨b.entry + 56,4,[]⟩,
   ⟨b.entry + 58,4,[]⟩]

theorem test24 (e : Loaded load a) (c : Testing a s 56) :
    ∃ t, Runs a (test24Log a.b) s t ∧ Testing a t (if a.input.tag ≠ 24 then 440 else 62) := by
  have z : (BitVec.ofNat 64 a.input.tag.toNat ≠ 24#64) ↔ a.input.tag ≠ 24 := by
    rw [ne_eq,ne_eq]
    rw [show ∀ u v : Address, u = v ↔ u.toNat = v.toNat from fun _ _ => ⟨congrArg _,BitVec.eq_of_toNat_eq⟩]
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := a.input.tag.toNat_lt; omega)]
    rw [←UInt8.toNat_inj]
    rfl
  have p : At (a := a) load s 56 :=
    ⟨by rw [←e.link.current];exact c.active.pc,c.active.frame.1⟩
  obtain ⟨r,m⟩ := one_addi e p (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0 rfl 24 rfl
  let u := regStep load.actualEntry 56 s 5 24
  change At (a := a) load u 58 at m
  have left : HasWord u 21 (BitVec.ofNat 64 a.input.tag.toNat) := c.tag.regKeep (by decide)
  have right : HasWord u 5 24#64 := word_set (validReg _ (by decide)) _
  obtain ⟨q,f⟩ := one_branch e m (by decide) (lhs := 21) (rhs := 5) (target := 440)
    .ne 382 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    left right rfl (pc_relative _ _ rfl) (by decide)
  simp only [Condition.holds,z,decide_eq_true_eq] at q f
  have path := r.append q
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (test24Log a.b) s (if a.input.tag ≠ 24 then
      jumpStep load.actualEntry 58 u (address load.actualEntry 440) else skipStep load.actualEntry 58 u) := by
    unfold test24Log
    rw [e.link.current]
    exact path
  by_cases take : a.input.tag ≠ 24
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    refine ⟨_,full,⟨?_,c.active.frame.mem f.frame rfl,?_,c.active.bank,?_⟩,?_,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact jump_keeps (c.active.stack.regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (c.active.out.regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (c.pos.regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (c.tag.regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (c.len.regKeep (by decide)) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    refine ⟨_,full,⟨?_,c.active.frame.mem f.frame rfl,?_,c.active.bank,?_⟩,?_,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact skip_keeps (c.active.stack.regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (c.active.out.regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (c.pos.regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (c.tag.regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (c.len.regKeep (by decide)) (by decide) (by decide)

def test15Log (b : Buffers) : List Event :=
  [⟨b.entry + 62,2,[]⟩,
   ⟨b.entry + 64,4,[]⟩]

theorem test15 (e : Loaded load a) (c : Testing a s 62) :
    ∃ t, Runs a (test15Log a.b) s t ∧ Testing a t (if a.input.content.length ≠ 15 then 440 else 68) := by
  have z : (BitVec.ofNat 64 a.input.content.length ≠ 15#64) ↔ a.input.content.length ≠ 15 := by
    rw [ne_eq,ne_eq]
    rw [show ∀ u v : Address, u = v ↔ u.toNat = v.toNat from fun _ _ => ⟨congrArg _,BitVec.eq_of_toNat_eq⟩]
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := e.source.stopFits; omega)]
    skip
    rfl
  have p : At (a := a) load s 62 :=
    ⟨by rw [←e.link.current];exact c.active.pc,c.active.frame.1⟩
  obtain ⟨r,m⟩ := one_addi e p (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0 rfl 15 rfl
  let u := regStep load.actualEntry 62 s 5 15
  change At (a := a) load u 64 at m
  have left : HasWord u 6 (BitVec.ofNat 64 a.input.content.length) := c.len.regKeep (by decide)
  have right : HasWord u 5 15#64 := word_set (validReg _ (by decide)) _
  obtain ⟨q,f⟩ := one_branch e m (by decide) (lhs := 6) (rhs := 5) (target := 440)
    .ne 376 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    left right rfl (pc_relative _ _ rfl) (by decide)
  simp only [Condition.holds,z,decide_eq_true_eq] at q f
  have path := r.append q
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (test15Log a.b) s (if a.input.content.length ≠ 15 then
      jumpStep load.actualEntry 64 u (address load.actualEntry 440) else skipStep load.actualEntry 64 u) := by
    unfold test15Log
    rw [e.link.current]
    exact path
  by_cases take : a.input.content.length ≠ 15
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    refine ⟨_,full,⟨?_,c.active.frame.mem f.frame rfl,?_,c.active.bank,?_⟩,?_,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact jump_keeps (c.active.stack.regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (c.active.out.regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (c.pos.regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (c.tag.regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (c.len.regKeep (by decide)) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    refine ⟨_,full,⟨?_,c.active.frame.mem f.frame rfl,?_,c.active.bank,?_⟩,?_,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact skip_keeps (c.active.stack.regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (c.active.out.regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (c.pos.regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (c.tag.regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (c.len.regKeep (by decide)) (by decide) (by decide)

def test13Log (b : Buffers) : List Event :=
  [⟨b.entry + 72,4,[]⟩,
   ⟨b.entry + 74,4,[]⟩]

theorem test13 (e : Loaded load a) (c : Testing a s 72) :
    ∃ t, Runs a (test13Log a.b) s t ∧ Testing a t (if a.input.content.length ≠ 13 then 440 else 78) := by
  have z : (BitVec.ofNat 64 a.input.content.length ≠ 13#64) ↔ a.input.content.length ≠ 13 := by
    rw [ne_eq,ne_eq]
    rw [show ∀ u v : Address, u = v ↔ u.toNat = v.toNat from fun _ _ => ⟨congrArg _,BitVec.eq_of_toNat_eq⟩]
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by have := e.source.stopFits; omega)]
    skip
    rfl
  have p : At (a := a) load s 72 :=
    ⟨by rw [←e.link.current];exact c.active.pc,c.active.frame.1⟩
  obtain ⟨r,m⟩ := one_addi e p (by decide) (src := 0) (dst := 5)
    (.inl rfl) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister])
    0 rfl 13 rfl
  let u := regStep load.actualEntry 72 s 5 13
  change At (a := a) load u 74 at m
  have left : HasWord u 6 (BitVec.ofNat 64 a.input.content.length) := c.len.regKeep (by decide)
  have right : HasWord u 5 13#64 := word_set (validReg _ (by decide)) _
  obtain ⟨q,f⟩ := one_branch e m (by decide) (lhs := 6) (rhs := 5) (target := 440)
    .ne 366 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    left right rfl (pc_relative _ _ rfl) (by decide)
  simp only [Condition.holds,z,decide_eq_true_eq] at q f
  have path := r.append q
  simp only [observe,e.width,List.cons_append,List.nil_append] at path
  have full : Runs a (test13Log a.b) s (if a.input.content.length ≠ 13 then
      jumpStep load.actualEntry 74 u (address load.actualEntry 440) else skipStep load.actualEntry 74 u) := by
    unfold test13Log
    rw [e.link.current]
    exact path
  by_cases take : a.input.content.length ≠ 13
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    refine ⟨_,full,⟨?_,c.active.frame.mem f.frame rfl,?_,c.active.bank,?_⟩,?_,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact jump_keeps (c.active.stack.regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (c.active.out.regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (c.pos.regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (c.tag.regKeep (by decide)) (by decide) (by decide)
    · exact jump_keeps (c.len.regKeep (by decide)) (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    refine ⟨_,full,⟨?_,c.active.frame.mem f.frame rfl,?_,c.active.bank,?_⟩,?_,?_,?_⟩
    · rw [e.link.current];exact f.pc
    · exact skip_keeps (c.active.stack.regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (c.active.out.regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (c.pos.regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (c.tag.regKeep (by decide)) (by decide) (by decide)
    · exact skip_keeps (c.len.regKeep (by decide)) (by decide) (by decide)


end Quic.DerTime.RISCV64
