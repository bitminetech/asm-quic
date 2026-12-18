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

def behindLog (b : Buffers) : List Event :=
  [⟨b.entry + 86,4,[]⟩]

theorem behindScope (e : Loaded load a) :
    Scoped .linuxRV a.b (behindLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 234 := rfl
  refine Scoped.cons (g.observed (d := 86) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem behind (e : Loaded load a) (c : Inspect a s m pos anchor node 86)
    (lo : pos < 2^64) (hi : right a.x.arena node < 2^64) :
    ∃ t, Runs a (behindLog a.b) s t ∧
      Inspect a t m pos anchor node (if right a.x.arena node ≤ pos then 106 else 90) := by
  have ln := c.link
  have it := ln.iter
  have h := it.active
  have p : At (a := a) load s 86 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨q,f⟩ := one_branch e p (by decide) (lhs := 19) (rhs := 7) (target := 106)
    .ge 20 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    it.position c.high rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt hi,decide_eq_true_eq] at q f
  simp only [observe,e.width] at q
  have full : Runs a (behindLog a.b) s (if right a.x.arena node ≤ pos then
      jumpStep load.actualEntry 86 s (address load.actualEntry 106) else skipStep load.actualEntry 86 s) := by
    unfold behindLog
    rw [e.entry]
    exact q
  by_cases take : right a.x.arena node ≤ pos
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    refine ⟨_,full,⟨⟨⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,?_,?_,?_,?_,?_,it.arena⟩,?_⟩,?_,?_,?_⟩⟩
    · rw [e.entry];exact f.pc
    · exact jump_keeps h.stack (by decide) (by decide)
    · exact jump_keeps h.out (by decide) (by decide)
    · exact jump_keeps it.state (by decide) (by decide)
    · exact jump_keeps it.limit (by decide) (by decide)
    · exact jump_keeps it.position (by decide) (by decide)
    · exact jump_keeps it.source (by decide) (by decide)
    · exact jump_keeps it.link (by decide) (by decide)
    · exact jump_keeps ln.successor (by decide) (by decide)
    · exact jump_keeps c.addr (by decide) (by decide)
    · exact jump_keeps c.low (by decide) (by decide)
    · exact jump_keeps c.high (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    refine ⟨_,full,⟨⟨⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,?_,?_,?_,?_,?_,it.arena⟩,?_⟩,?_,?_,?_⟩⟩
    · rw [e.entry];exact f.pc
    · exact skip_keeps h.stack (by decide) (by decide)
    · exact skip_keeps h.out (by decide) (by decide)
    · exact skip_keeps it.state (by decide) (by decide)
    · exact skip_keeps it.limit (by decide) (by decide)
    · exact skip_keeps it.position (by decide) (by decide)
    · exact skip_keeps it.source (by decide) (by decide)
    · exact skip_keeps it.link (by decide) (by decide)
    · exact skip_keeps ln.successor (by decide) (by decide)
    · exact skip_keeps c.addr (by decide) (by decide)
    · exact skip_keeps c.low (by decide) (by decide)
    · exact skip_keeps c.high (by decide) (by decide)

def hasGapLog (b : Buffers) : List Event :=
  [⟨b.entry + 90,4,[]⟩]

theorem hasGapScope (e : Loaded load a) :
    Scoped .linuxRV a.b (hasGapLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 234 := rfl
  refine Scoped.cons (g.observed (d := 90) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem hasGap (e : Loaded load a) (c : Inspect a s m pos anchor node 90)
    (lo : pos < 2^64) (hi : left a.x.arena node < 2^64) :
    ∃ t, Runs a (hasGapLog a.b) s t ∧
      Inspect a t m pos anchor node (if pos < left a.x.arena node then 110 else 94) := by
  have ln := c.link
  have it := ln.iter
  have h := it.active
  have p : At (a := a) load s 90 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨q,f⟩ := one_bltu e p (by decide) (lhs := 19) (rhs := 6) (target := 110)
    20 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    it.position c.low rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt hi,decide_eq_true_eq] at q f
  simp only [observe,e.width] at q
  have full : Runs a (hasGapLog a.b) s (if pos < left a.x.arena node then
      jumpStep load.actualEntry 90 s (address load.actualEntry 110) else skipStep load.actualEntry 90 s) := by
    unfold hasGapLog
    rw [e.entry]
    exact q
  by_cases take : pos < left a.x.arena node
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    refine ⟨_,full,⟨⟨⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,?_,?_,?_,?_,?_,it.arena⟩,?_⟩,?_,?_,?_⟩⟩
    · rw [e.entry];exact f.pc
    · exact jump_keeps h.stack (by decide) (by decide)
    · exact jump_keeps h.out (by decide) (by decide)
    · exact jump_keeps it.state (by decide) (by decide)
    · exact jump_keeps it.limit (by decide) (by decide)
    · exact jump_keeps it.position (by decide) (by decide)
    · exact jump_keeps it.source (by decide) (by decide)
    · exact jump_keeps it.link (by decide) (by decide)
    · exact jump_keeps ln.successor (by decide) (by decide)
    · exact jump_keeps c.addr (by decide) (by decide)
    · exact jump_keeps c.low (by decide) (by decide)
    · exact jump_keeps c.high (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    refine ⟨_,full,⟨⟨⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,?_,?_,?_,?_,?_,it.arena⟩,?_⟩,?_,?_,?_⟩⟩
    · rw [e.entry];exact f.pc
    · exact skip_keeps h.stack (by decide) (by decide)
    · exact skip_keeps h.out (by decide) (by decide)
    · exact skip_keeps it.state (by decide) (by decide)
    · exact skip_keeps it.limit (by decide) (by decide)
    · exact skip_keeps it.position (by decide) (by decide)
    · exact skip_keeps it.source (by decide) (by decide)
    · exact skip_keeps it.link (by decide) (by decide)
    · exact skip_keeps ln.successor (by decide) (by decide)
    · exact skip_keeps c.addr (by decide) (by decide)
    · exact skip_keeps c.low (by decide) (by decide)
    · exact skip_keeps c.high (by decide) (by decide)

def coveredLog (b : Buffers) : List Event :=
  [⟨b.entry + 94,4,[]⟩]

theorem coveredScope (e : Loaded load a) :
    Scoped .linuxRV a.b (coveredLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 234 := rfl
  refine Scoped.cons (g.observed (d := 94) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

theorem covered (e : Loaded load a) (c : Inspect a s m pos anchor node 94)
    (lo : right a.x.arena node < 2^64) (hi : a.x.request.stop < 2^64) :
    ∃ t, Runs a (coveredLog a.b) s t ∧
      Inspect a t m pos anchor node (if a.x.request.stop ≤ right a.x.arena node then 194 else 98) := by
  have ln := c.link
  have it := ln.iter
  have h := it.active
  have p : At (a := a) load s 94 := ⟨by rw [←e.entry];exact h.pc,h.frame.1⟩
  obtain ⟨q,f⟩ := one_branch e p (by decide) (lhs := 7) (rhs := 21) (target := 194)
    .ge 100 _ _ (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide)))
    c.high it.limit rfl (pc_relative _ _ rfl) (by decide)
  simp only [Quic.HeapFree.RISCV64.Condition.holds,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lo,Nat.mod_eq_of_lt hi,decide_eq_true_eq] at q f
  simp only [observe,e.width] at q
  have full : Runs a (coveredLog a.b) s (if a.x.request.stop ≤ right a.x.arena node then
      jumpStep load.actualEntry 94 s (address load.actualEntry 194) else skipStep load.actualEntry 94 s) := by
    unfold coveredLog
    rw [e.entry]
    exact q
  by_cases take : a.x.request.stop ≤ right a.x.arena node
  · rw [if_pos take] at full f ⊢
    rw [if_pos take] at f
    refine ⟨_,full,⟨⟨⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,?_,?_,?_,?_,?_,it.arena⟩,?_⟩,?_,?_,?_⟩⟩
    · rw [e.entry];exact f.pc
    · exact jump_keeps h.stack (by decide) (by decide)
    · exact jump_keeps h.out (by decide) (by decide)
    · exact jump_keeps it.state (by decide) (by decide)
    · exact jump_keeps it.limit (by decide) (by decide)
    · exact jump_keeps it.position (by decide) (by decide)
    · exact jump_keeps it.source (by decide) (by decide)
    · exact jump_keeps it.link (by decide) (by decide)
    · exact jump_keeps ln.successor (by decide) (by decide)
    · exact jump_keeps c.addr (by decide) (by decide)
    · exact jump_keeps c.low (by decide) (by decide)
    · exact jump_keeps c.high (by decide) (by decide)
  · rw [if_neg take] at full f ⊢
    rw [if_neg take] at f
    refine ⟨_,full,⟨⟨⟨⟨?_,h.frame.mem f.frame rfl,?_,h.bank,?_⟩,?_,?_,?_,?_,?_,it.arena⟩,?_⟩,?_,?_,?_⟩⟩
    · rw [e.entry];exact f.pc
    · exact skip_keeps h.stack (by decide) (by decide)
    · exact skip_keeps h.out (by decide) (by decide)
    · exact skip_keeps it.state (by decide) (by decide)
    · exact skip_keeps it.limit (by decide) (by decide)
    · exact skip_keeps it.position (by decide) (by decide)
    · exact skip_keeps it.source (by decide) (by decide)
    · exact skip_keeps it.link (by decide) (by decide)
    · exact skip_keeps ln.successor (by decide) (by decide)
    · exact skip_keeps c.addr (by decide) (by decide)
    · exact skip_keeps c.low (by decide) (by decide)
    · exact skip_keeps c.high (by decide) (by decide)


end Quic.SegmentAdd.RISCV64
