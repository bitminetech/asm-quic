import Proofs.QuicCertExtsRISCV64Opening

noncomputable section
namespace Quic.CertExts.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CertExts.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}



structure EndFields (a : Invocation) (s : RAMMachine) (pc : Nat) (r : Result) : Prop where
  live : Live a s pc
  first : HasWord s 14 (lo r)
  last : HasWord s 15 (hi r)

def resultLog (b : Buffers)  : List Event :=
  [⟨b.entry + 552,4,[(.read,b.slot .linuxRV 48,8)]⟩,
   ⟨b.entry + 554,2,[(.read,b.slot .linuxRV 56,8)]⟩]

theorem resultScope (e : Loaded load a) :
    Scoped .linuxRV a.b (resultLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 552) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,a.b.slot .linuxRV 48,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
  refine Scoped.cons (g.observed (d := 554) (w := 2) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,a.b.slot .linuxRV 56,8) from .inr (.inr (g.slotInside (by decide) (by decide)).2)))) ?_
  exact Scoped.empty

theorem readResult (e : Loaded load a) {r : Result} (h : Live a s 552)
    (result : Accumulator .linuxRV a.b (bytes a s) r) :
    ∃ t, Runs a (resultLog a.b) s t ∧ EndFields a t 556 r := by
  have g := e.geometry
  have slot0 := (g.slotInside (off := 48) (n := 8) (by decide) (by decide)).2
  have slot1 := (g.slotInside (off := 56) (n := 8) (by decide) (by decide)).2
  have p0 : At (a := a) load s 552 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have sp0 : HasWord s 2 (frameBase a.b) := h.stack
  have ptr0 : frameBase a.b + 160 = a.b.slot .linuxRV 48 := slotAt a.b 48
  have align0 : (a.b.slot .linuxRV 48).toNat % 8 = 0 := by
    rw [g.stageOffset (by decide)];have := g.facts.alignment;omega
  have val0 : mappedBytes (mapping a s) (a.b.slot .linuxRV 48) 8 = lo r :=
    (mappedWord (m := bytes a s) (subvalid g.stack slot0) rfl).trans result.beginWord
  obtain ⟨r0,p1⟩ := one_load8 e p0 (by decide) (src := 2) (dst := 14)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp0 160 rfl
    _ ptr0 ⟨.inr (.inr (.inr rfl)),align0,.inr (.inr slot0)⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val0] at r0 p1
  let u := regStep load.actualEntry 552 s 14 (lo r)
  change At (a := a) load u 554 at p1
  have see0 : reg s .x2 = frameBase a.b := by
    have word : s.regs.get? .x2 = some (frameBase a.b) := sp0
    simp [reg,word]
  have sp1 : HasWord u 2 (frameBase a.b) := (h.stack).regKeep (by decide)
  have ptr1 : frameBase a.b + 168 = a.b.slot .linuxRV 56 := slotAt a.b 56
  have align1 : (a.b.slot .linuxRV 56).toNat % 8 = 0 := by
    rw [g.stageOffset (by decide)];have := g.facts.alignment;omega
  have val1 : mappedBytes (mapping a u) (a.b.slot .linuxRV 56) 8 = hi r :=
    (mappedWord (m := bytes a s) (subvalid g.stack slot1) rfl).trans result.endWord
  obtain ⟨r1,p2⟩ := one_load8 e p1 (by decide) (src := 2) (dst := 15)
    (.inr (validReg _ (by decide))) (validReg _ (by decide)) _ sp1 168 rfl
    _ ptr1 ⟨.inr (.inr (.inr rfl)),align1,.inr (.inr slot1)⟩
    (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [val1] at r1 p2
  let t := regStep load.actualEntry 554 u 15 (hi r)
  change At (a := a) load t 556 at p2
  have see1 : reg u .x2 = frameBase a.b := by
    have word : u.regs.get? .x2 = some (frameBase a.b) := sp1
    simp [reg,word]
  have path := r0.append r1
  simp only [observe,e.width,List.cons_append,List.nil_append,see0,see1,ptr0,ptr1] at path
  refine ⟨t,?_,⟨?_,h.frame.mem p2.frame rfl,sp1.regKeep (by decide),h.bank,?_⟩,?_,word_set (validReg _ (by decide)) _⟩
  · unfold resultLog
    rw [e.link.current];exact path
  · rw [e.link.current];exact p2.pc
  · exact ((h.out).regKeep (by decide)).regKeep (by decide)
  · exact (word_set (n := 14) (validReg _ (by decide)) _).regKeep (by decide)

def presentLog (b : Buffers) : List Event := [⟨b.entry + 556,4,[]⟩]
def markLog (b : Buffers) : List Event := [⟨b.entry + 558,2,[]⟩,
   ⟨b.entry + 560,4,[]⟩]

theorem presentScope (e : Loaded load a) :
    Scoped .linuxRV a.b (presentLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 556) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty
theorem markScope (e : Loaded load a) :
    Scoped .linuxRV a.b (markLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 616 := rfl
  refine Scoped.cons (g.observed (d := 558) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 560) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem checkPresence (e : Loaded load a) {r : Result} (c : EndFields a s 556 r)
    :
    ∃ t, Runs a (presentLog a.b) s t ∧ EndFields a t (if lo r = 0 then 562 else 558) r := by
  have h := c.live
  have p : At (a := a) load s 556 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨q,f⟩ := one_branch e p (by decide) (lhs := 14) (rhs := 0) (target := 562)
    .eq 6 _ 0 (.inr (validReg _ (by decide))) (.inl rfl) c.first rfl
    rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,decide_eq_true_eq] at q f
  have path : Runs a (presentLog a.b) s (if lo r = 0 then
      jumpStep load.actualEntry 556 s (address load.actualEntry 562) else skipStep load.actualEntry 556 s) := by
    unfold presentLog
    rw [e.link.current]
    simp only [observe,e.width] at q
    exact q
  by_cases empty : lo r = 0
  · rw [if_pos empty] at path f ⊢
    rw [if_pos empty] at f
    refine ⟨_,path,⟨?_,h.frame.mem f.frame rfl,jump_keeps h.stack (by decide) (by decide),h.bank,
      jump_keeps h.out (by decide) (by decide)⟩,jump_keeps c.first (by decide) (by decide),
      jump_keeps c.last (by decide) (by decide)⟩
    rw [e.link.current];exact f.pc
  · rw [if_neg empty] at path f ⊢
    rw [if_neg empty] at f
    refine ⟨_,path,⟨?_,h.frame.mem f.frame rfl,skip_keeps h.stack (by decide) (by decide),h.bank,
      skip_keeps h.out (by decide) (by decide)⟩,skip_keeps c.first (by decide) (by decide),
      skip_keeps c.last (by decide) (by decide)⟩
    rw [e.link.current];exact f.pc

theorem markFound (e : Loaded load a) {r : Result} (c : EndFields a s 558 r) (found : r.found = true) :
    ∃ t, Runs a (markLog a.b) s t ∧ Answer a t r := by
  have h := c.live
  have one : flag r = 1 := by simp [flag,found]
  have p : At (a := a) load s 558 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨r0,p1⟩ := one_addi e p (by decide) (src := 0) (dst := 13) (.inl rfl)
    (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) 0 rfl 1 rfl
  let u := regStep load.actualEntry 558 s 13 1
  change At (a := a) load u 560 at p1
  obtain ⟨r1,p2⟩ := one_jal e p1 (by decide) (dest := 568) 8 rfl (pc_relative _ _ rfl) (by decide)
  have run := r0.append r1
  simp only [observe,e.width,List.cons_append,List.nil_append] at run
  have val : HasWord u 13 (flag r) := by rw [one]; exact word_set (validReg _ (by decide)) _
  refine ⟨_,?_,⟨?_,h.frame.mem p2.frame rfl,jump_keeps (h.stack.regKeep (by decide)) (by decide) (by decide),
    h.bank,jump_keeps (h.out.regKeep (by decide)) (by decide) (by decide)⟩,
    jump_keeps val (by decide) (by decide),jump_keeps (c.first.regKeep (by decide)) (by decide) (by decide),
    jump_keeps (c.last.regKeep (by decide)) (by decide) (by decide)⟩
  · unfold markLog
    rw [e.link.current];exact run
  · rw [e.link.current];exact p2.pc

end Quic.CertExts.RISCV64
