import Proofs.QuicSegmentAddRISCV64Compare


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

variable {m : Bytes} {pos anchor node : Nat}

def finishedLog (b : Buffers) : List Event :=
  [⟨b.entry + 60,4,[]⟩]

theorem finishedScope (e : Loaded load a) :
    Scoped .linuxRV a.b (finishedLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 234 := rfl
  refine Scoped.cons (g.observed (d := 60) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem finished (e : Loaded load a) (c : Iteration a s 60 m pos anchor)
    (lo : pos < 2^64) (hi : a.x.request.stop < 2^64) :
    ∃ t, Runs a (finishedLog a.b) s t ∧
      Iteration a t (if a.x.request.stop ≤ pos then 194 else 64) m pos anchor := by
  have it := c
  have h := it.active
  have p : At (a := a) load s 60 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨q,f⟩ := one_branch e p (by decide) (lhs := 19) (rhs := 21) (target := 194)
    .ge 134 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    it.position it.limit rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt hi,decide_eq_true_eq] at q f
  simp only [observe,e.width] at q
  have full : Runs a (finishedLog a.b) s (if a.x.request.stop ≤ pos then
      jumpStep load.actualEntry 60 s (address load.actualEntry 194) else skipStep load.actualEntry 60 s) := by
    unfold finishedLog
    rw [e.entry]
    exact q
  by_cases take : a.x.request.stop ≤ pos
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    refine ⟨_,full,⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,?_,?_,?_,?_,?_,it.arena⟩⟩
    · rw [e.entry];exact f.pc
    · exact jump_keeps h.stack (by decide) (by decide)
    · exact jump_keeps h.out (by decide) (by decide)
    · exact jump_keeps it.state (by decide) (by decide)
    · exact jump_keeps it.limit (by decide) (by decide)
    · exact jump_keeps it.position (by decide) (by decide)
    · exact jump_keeps it.source (by decide) (by decide)
    · exact jump_keeps it.link (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    refine ⟨_,full,⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,?_,?_,?_,?_,?_,it.arena⟩⟩
    · rw [e.entry];exact f.pc
    · exact skip_keeps h.stack (by decide) (by decide)
    · exact skip_keeps h.out (by decide) (by decide)
    · exact skip_keeps it.state (by decide) (by decide)
    · exact skip_keeps it.limit (by decide) (by decide)
    · exact skip_keeps it.position (by decide) (by decide)
    · exact skip_keeps it.source (by decide) (by decide)
    · exact skip_keeps it.link (by decide) (by decide)

def isNullLog (b : Buffers) : List Event :=
  [⟨b.entry + 68,4,[]⟩]

theorem isNullScope (e : Loaded load a) :
    Scoped .linuxRV a.b (isNullLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 234 := rfl
  refine Scoped.cons (g.observed (d := 68) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem isNull (e : Loaded load a) (c : Linked a s m pos anchor node 68)
    (lo : node < 2^64) :
    ∃ t, Runs a (isNullLog a.b) s t ∧
      Linked a t m pos anchor node (if node = 0 then 116 else 72) := by
  have ln := c
  have it := ln.iter
  have h := it.active
  have p : At (a := a) load s 68 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨q,f⟩ := one_branch e p (by decide) (lhs := 23) (rhs := 0) (target := 116)
    .eq 48 _ 0#64 (.inr (validReg _ (by decide))) (.inl rfl)
    ln.successor rfl rfl (pc_relative _ _ rfl) (by decide)
  have cond : decide (BitVec.ofNat 64 node = 0#64) = decide (node = 0) := by
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq,←BitVec.toNat_inj,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo]
    try rfl
  simp only [Quic.HeapFree.RISCV64.Condition.holds,cond,decide_eq_true_eq] at q f
  simp only [observe,e.width] at q
  have full : Runs a (isNullLog a.b) s (if node = 0 then
      jumpStep load.actualEntry 68 s (address load.actualEntry 116) else skipStep load.actualEntry 68 s) := by
    unfold isNullLog
    rw [e.entry]
    exact q
  by_cases take : node = 0
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    refine ⟨_,full,⟨⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,?_,?_,?_,?_,?_,it.arena⟩,?_⟩⟩
    · rw [e.entry];exact f.pc
    · exact jump_keeps h.stack (by decide) (by decide)
    · exact jump_keeps h.out (by decide) (by decide)
    · exact jump_keeps it.state (by decide) (by decide)
    · exact jump_keeps it.limit (by decide) (by decide)
    · exact jump_keeps it.position (by decide) (by decide)
    · exact jump_keeps it.source (by decide) (by decide)
    · exact jump_keeps it.link (by decide) (by decide)
    · exact jump_keeps ln.successor (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    refine ⟨_,full,⟨⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,?_,?_,?_,?_,?_,it.arena⟩,?_⟩⟩
    · rw [e.entry];exact f.pc
    · exact skip_keeps h.stack (by decide) (by decide)
    · exact skip_keeps h.out (by decide) (by decide)
    · exact skip_keeps it.state (by decide) (by decide)
    · exact skip_keeps it.limit (by decide) (by decide)
    · exact skip_keeps it.position (by decide) (by decide)
    · exact skip_keeps it.source (by decide) (by decide)
    · exact skip_keeps it.link (by decide) (by decide)
    · exact skip_keeps ln.successor (by decide) (by decide)


end Quic.SegmentAdd.RISCV64
