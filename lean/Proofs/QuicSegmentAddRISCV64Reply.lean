import Proofs.QuicSegmentAddRISCV64Resumed


noncomputable section
namespace Quic.SegmentAdd.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.SegmentAdd.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


variable {m : Bytes} {g : Gap} {node : Nat}

structure Reply (a : Invocation) (s : RAMMachine) (m : Bytes) (g : Gap) (node off : Nat) : Prop where
  iter : Iteration a s off (allocatedArena m g) g.start g.link
  locals : Locals a s g
  successor : HasWord s 10 (BitVec.ofNat 64 node)

def replyLog (b : Buffers) : List Event :=
  [⟨b.entry + 136,4,[(.read,frameBase b + 120,8)]⟩]

theorem replyScope (e : Loaded load a) :
    Scoped .linuxRV a.b (replyLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 234 := rfl
  refine Scoped.cons (g.observed (d := 136) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.read,frameBase a.b + 120,8) from .inr (.inr (.inr (Geometry.inStack (frameStore e 120 8 (by decide) (by decide)))))))) ?_
  exact Scoped.empty

theorem readReply (e : Loaded load a) (r : Resumed a s 136 m g)
    (w : wordAt (bytes a s) (a.b.output .linuxRV) = BitVec.ofNat 64 node) :
    ∃ t, Runs a (replyLog a.b) s t ∧ Reply a t m g node 138 := by
  have it := r.iter
  have h := it.active
  have slot := e.geometry.output
  have fit := subvalid e.geometry.scratch slot.1
  rw [outputAddr] at slot fit w
  have p48 : At (a := a) load s 136 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  have result : mappedBytes (mapping a s) (frameBase a.b+120) 8 = BitVec.ofNat 64 node :=
    (mappedWord (m := bytes a s) fit rfl).trans w
  obtain ⟨q,f⟩ := one_load8 e p48 (by decide) (src := 2) (dst := 10) (.inr (validReg _ (by decide))) (validReg _ (by decide))
    _ h.stack 120 rfl (frameBase a.b+120) rfl
    ⟨by decide,slot.2.2,.inr (.inr (.inr (Geometry.inStack slot.1)))⟩ (.inl (by simp [xreg,duringCall,volatileReg,ScratchRegister]))
  rw [result] at q f
  let u := regStep load.actualEntry 136 s 10 (BitVec.ofNat 64 node)
  change At (a := a) load u 138 at f
  have sp : reg s .x2 = frameBase a.b := by
    have val : s.regs.get? .x2 = some (frameBase a.b) := h.stack
    simp [reg,val]
  simp only [observe,e.width,sp] at q
  refine ⟨u,?_,⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,?_,?_,?_,?_,?_,it.arena⟩,
    ⟨?_,?_⟩,word_set (validReg _ (by decide)) _⟩
  · unfold replyLog;rw [e.entry];exact q
  · rw [e.entry];exact f.pc
  · exact (h.stack).regKeep (by decide)
  · exact (h.out).regKeep (by decide)
  · exact (it.state).regKeep (by decide)
  · exact (it.limit).regKeep (by decide)
  · exact (it.position).regKeep (by decide)
  · exact (it.source).regKeep (by decide)
  · exact (it.link).regKeep (by decide)
  · exact (r.locals.successor).regKeep (by decide)
  · exact (r.locals.stop).regKeep (by decide)

def emptyTestLog (b : Buffers) : List Event :=
  [⟨b.entry + 138,2,[]⟩]

theorem emptyTestScope (e : Loaded load a) :
    Scoped .linuxRV a.b (emptyTestLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 234 := rfl
  refine Scoped.cons (g.observed (d := 138) (w := 2) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem emptyTest (e : Loaded load a) (c : Reply a s m g node 138)
    (lo : node < 2^64) :
    ∃ t, Runs a (emptyTestLog a.b) s t ∧
      Reply a t m g node (if node = 0 then 190 else 140) := by
  have ln := c
  have it := ln.iter
  have h := it.active
  have p : At (a := a) load s 138 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨q,f⟩ := one_branch e p (by decide) (lhs := 10) (rhs := 0) (target := 190)
    .eq 52 _ 0#64 (.inr (validReg _ (by decide))) (.inl rfl)
    ln.successor rfl rfl (pc_relative _ _ rfl) (by decide)
  have cond : decide (BitVec.ofNat 64 node = 0#64) = decide (node = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,←BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo]
    try rfl
  simp only [Quic.HeapFree.RISCV64.Condition.holds,cond,decide_eq_true_eq] at q f
  simp only [observe,e.width] at q
  have full : Runs a (emptyTestLog a.b) s (if node = 0 then
      jumpStep load.actualEntry 138 s (address load.actualEntry 190) else skipStep load.actualEntry 138 s) := by
    unfold emptyTestLog
    rw [e.entry]
    exact q
  by_cases take : node = 0
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    refine ⟨_,full,⟨⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,?_,?_,?_,?_,?_,it.arena⟩,⟨?_,?_⟩,?_⟩⟩
    · rw [e.entry];exact f.pc
    · exact jump_keeps h.stack (by decide) (by decide)
    · exact jump_keeps h.out (by decide) (by decide)
    · exact jump_keeps it.state (by decide) (by decide)
    · exact jump_keeps it.limit (by decide) (by decide)
    · exact jump_keeps it.position (by decide) (by decide)
    · exact jump_keeps it.source (by decide) (by decide)
    · exact jump_keeps it.link (by decide) (by decide)
    · exact jump_keeps ln.locals.successor (by decide) (by decide)
    · exact jump_keeps ln.locals.stop (by decide) (by decide)
    · exact jump_keeps ln.successor (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    refine ⟨_,full,⟨⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,?_,?_,?_,?_,?_,it.arena⟩,⟨?_,?_⟩,?_⟩⟩
    · rw [e.entry];exact f.pc
    · exact skip_keeps h.stack (by decide) (by decide)
    · exact skip_keeps h.out (by decide) (by decide)
    · exact skip_keeps it.state (by decide) (by decide)
    · exact skip_keeps it.limit (by decide) (by decide)
    · exact skip_keeps it.position (by decide) (by decide)
    · exact skip_keeps it.source (by decide) (by decide)
    · exact skip_keeps it.link (by decide) (by decide)
    · exact skip_keeps ln.locals.successor (by decide) (by decide)
    · exact skip_keeps ln.locals.stop (by decide) (by decide)
    · exact skip_keeps ln.successor (by decide) (by decide)


end Quic.SegmentAdd.RISCV64
