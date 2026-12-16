import Proofs.QuicDiscardSpaceRISCV64Scope
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



theorem check_beforeSpace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (beforeSpace (buffers a)) 21 := by
  have g := e.geometry
  refine ⟨?_,Nat.le_refl _⟩
  erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 0 (by decide); simp),
    (by apply siteBound g 2 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stackFit g (d := 0) (by decide)).1),
    (by apply siteBound g 4 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stackFit g (d := 8) (by decide)).1),
    (by apply siteBound g 6 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stackFit g (d := 16) (by decide)).1),
    (by apply siteBound g 8 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stackFit g (d := 24) (by decide)).1),
    (by apply siteBound g 10 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stackFit g (d := 32) (by decide)).1),
    (by apply siteBound g 12 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stackFit g (d := 40) (by decide)).1),
    (by apply siteBound g 14 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stackFit g (d := 48) (by decide)).1),
    (by apply siteBound g 16 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stackFit g (d := 56) (by decide)).1),
    (by apply siteBound g 18 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stackFit g (d := 64) (by decide)).1),
    (by apply siteBound g 20 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stackFit g (d := 72) (by decide)).1),
    (by apply siteBound g 22 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stackFit g (d := 80) (by decide)).1),
    (by apply siteBound g 24 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stackFit g (d := 88) (by decide)).1),
    (by apply siteBound g 26 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stackFit g (d := 96) (by decide)).1),
    (by apply siteBound g 28 (by decide); simp),
    (by apply siteBound g 30 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inl ⟨Nat.le_refl _,Nat.add_le_add_left (by decide : 8 ≤ 16) _⟩)),
    (by apply siteBound g 32 (by decide); simp),
    (by apply siteBound g 34 (by decide); simp),
    (by apply siteBound g 36 (by decide); simp),
    (by apply siteBound g 40 (by decide); simp),
    (by apply siteBound g 42 (by decide); simp)⟩

theorem check_afterSpace (e : Loaded l a) :
    Fits .linuxRV (buffers a) (afterSpace a) 5 := by
  have g := e.geometry
  refine ⟨?_,Nat.le_refl _⟩
  erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 46 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stackFit g (d := 112) (by decide)).1))),
    (by apply siteBound g 48 (by decide); simp),
    (by apply siteBound g 50 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((flag_field a).area g)),
    (by apply siteBound g 54 (by decide); simp),
    (by apply siteBound g 58 (by decide); simp)⟩

theorem check_mark (e : Loaded l a) :
    Fits .linuxRV (buffers a) (markTrace (buffers a) (pn a) ++ [callEvent (buffers a) .records]) 5 := by
  have g := e.geometry
  refine ⟨?_,Nat.le_refl _⟩
  erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 62 (by decide); simp),
    (by apply siteBound g 64 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((flag_field a).area g)),
    (by apply siteBound g 68 (by decide); simp),
    (by apply siteBound g 70 (by decide); simp),
    (by apply siteBound g 72 (by decide); simp)⟩

theorem check_send (e : Loaded l a) :
    Fits .linuxRV (buffers a) (freeSetup (buffers a) (pn a) .send ++ [callEvent (buffers a) .tx]) 5 := by
  have g := e.geometry
  refine ⟨?_,Nat.le_refl _⟩
  erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 76 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((pn_field a 368 (by decide) (by decide)).area g)),
    (by apply siteBound g 80 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stackFit g (d := 112) (by decide)).1),
    (by apply siteBound g 82 (by decide); simp),
    (by apply siteBound g 84 (by decide); simp),
    (by apply siteBound g 86 (by decide); simp)⟩

theorem check_receive (e : Loaded l a) :
    Fits .linuxRV (buffers a) (freeSetup (buffers a) (pn a) .receive ++ [callEvent (buffers a) .rx]) 5 := by
  have g := e.geometry
  refine ⟨?_,Nat.le_refl _⟩
  erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 90 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((pn_field a 392 (by decide) (by decide)).area g)),
    (by apply siteBound g 94 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stackFit g (d := 112) (by decide)).1),
    (by apply siteBound g 96 (by decide); simp),
    (by apply siteBound g 98 (by decide); simp),
    (by apply siteBound g 100 (by decide); simp)⟩

theorem check_beforeTimer (e : Loaded l a) :
    Fits .linuxRV (buffers a) (beforeTimer a) 14 := by
  have g := e.geometry
  refine ⟨?_,Nat.le_refl _⟩
  erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 104 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((pn_field a 368 (by decide) (by decide)).area g)),
    (by apply siteBound g 108 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((pn_field a 392 (by decide) (by decide)).area g)),
    (by apply siteBound g 112 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((pn_field a 376 (by decide) (by decide)).area g)),
    (by apply siteBound g 116 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((pn_field a 384 (by decide) (by decide)).area g)),
    (by apply siteBound g 120 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((pn_field a 40 (by decide) (by decide)).area g)),
    (by apply siteBound g 124 (by decide); simp),
    (by apply siteBound g 126 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((pn_field a 48 (by decide) (by decide)).area g)),
    (by apply siteBound g 130 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((pn_field a 56 (by decide) (by decide)).area g)),
    (by apply siteBound g 134 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((pn_field a 64 (by decide) (by decide)).area g)),
    (by apply siteBound g 138 (by decide); simp),
    (by apply siteBound g 142 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.connField 2296 (by decide) (by decide)).area g)),
    (by apply siteBound g 146 (by decide); simp),
    (by apply siteBound g 148 (by decide); simp),
    (by apply siteBound g 152 (by decide); simp)⟩

theorem check_epilogue (e : Loaded l a) :
    Fits .linuxRV (buffers a) (returnTrace (buffers a)) 15 := by
  have g := e.geometry
  refine ⟨?_,Nat.le_refl _⟩
  erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 156 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stackFit g (d := 0) (by decide)).1))),
    (by apply siteBound g 158 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stackFit g (d := 8) (by decide)).1))),
    (by apply siteBound g 160 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stackFit g (d := 16) (by decide)).1))),
    (by apply siteBound g 162 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stackFit g (d := 24) (by decide)).1))),
    (by apply siteBound g 164 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stackFit g (d := 32) (by decide)).1))),
    (by apply siteBound g 166 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stackFit g (d := 40) (by decide)).1))),
    (by apply siteBound g 168 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stackFit g (d := 48) (by decide)).1))),
    (by apply siteBound g 170 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stackFit g (d := 56) (by decide)).1))),
    (by apply siteBound g 172 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stackFit g (d := 64) (by decide)).1))),
    (by apply siteBound g 174 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stackFit g (d := 72) (by decide)).1))),
    (by apply siteBound g 176 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stackFit g (d := 80) (by decide)).1))),
    (by apply siteBound g 178 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stackFit g (d := 88) (by decide)).1))),
    (by apply siteBound g 180 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stackFit g (d := 96) (by decide)).1))),
    (by apply siteBound g 182 (by decide); simp),
    (by apply siteBound g 184 (by decide); simp)⟩

end Quic.DiscardSpace.Machine.RISCV64
