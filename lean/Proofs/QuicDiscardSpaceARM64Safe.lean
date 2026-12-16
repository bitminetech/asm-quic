import Proofs.QuicDiscardSpaceARM64Scope
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 1900000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



theorem check_beforeSpace (e : Loaded l a) :
    Fits os.profile (buffers a) (beforeSpace (buffers a)) 14 := by
  have g := e.geometry
  refine ⟨?_,Nat.le_refl _⟩
  erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 0 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stack_room g 0 16 (by decide) (by decide))),
    (by apply siteBound g 4 (by decide); simp),
    (by apply siteBound g 8 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stack_room g 16 16 (by decide) (by decide))),
    (by apply siteBound g 12 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stack_room g 32 16 (by decide) (by decide))),
    (by apply siteBound g 16 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stack_room g 48 16 (by decide) (by decide))),
    (by apply siteBound g 20 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stack_room g 64 16 (by decide) (by decide))),
    (by apply siteBound g 24 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stack_room g 80 16 (by decide) (by decide))),
    (by apply siteBound g 28 (by decide); simp),
    (by apply siteBound g 32 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inl ⟨Nat.le_refl _,Nat.add_le_add_left (by decide : 8 ≤ 16) _⟩)),
    (by apply siteBound g 36 (by decide); simp),
    (by apply siteBound g 40 (by decide); simp),
    (by apply siteBound g 44 (by decide); simp),
    (by apply siteBound g 48 (by decide); simp),
    (by apply siteBound g 52 (by decide); simp)⟩

theorem check_afterSpace (e : Loaded l a) :
    Fits os.profile (buffers a) (afterSpace a) 5 := by
  have g := e.geometry
  refine ⟨?_,Nat.le_refl _⟩
  erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 56 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stack_room g 96 8 (by decide) (by decide))))),
    (by apply siteBound g 60 (by decide); simp),
    (by apply siteBound g 64 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((flag_field a).area g)),
    (by apply siteBound g 68 (by decide); simp),
    (by apply siteBound g 72 (by decide); simp)⟩

theorem check_mark (e : Loaded l a) :
    Fits os.profile (buffers a) (markTrace (buffers a) (pn a) ++ [callEvent (buffers a) .records]) 5 := by
  have g := e.geometry
  refine ⟨?_,Nat.le_refl _⟩
  erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 76 (by decide); simp),
    (by apply siteBound g 80 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((flag_field a).area g)),
    (by apply siteBound g 84 (by decide); simp),
    (by apply siteBound g 88 (by decide); simp),
    (by apply siteBound g 92 (by decide); simp)⟩

theorem check_send (e : Loaded l a) :
    Fits os.profile (buffers a) (freeSetup (buffers a) (pn a) .send ++ [callEvent (buffers a) .tx]) 5 := by
  have g := e.geometry
  refine ⟨?_,Nat.le_refl _⟩
  erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 96 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((pn_field a 368 (by decide) (by decide)).area g)),
    (by apply siteBound g 100 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stack_room g 96 8 (by decide) (by decide))),
    (by apply siteBound g 104 (by decide); simp),
    (by apply siteBound g 108 (by decide); simp),
    (by apply siteBound g 112 (by decide); simp)⟩

theorem check_receive (e : Loaded l a) :
    Fits os.profile (buffers a) (freeSetup (buffers a) (pn a) .receive ++ [callEvent (buffers a) .rx]) 5 := by
  have g := e.geometry
  refine ⟨?_,Nat.le_refl _⟩
  erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 116 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((pn_field a 392 (by decide) (by decide)).area g)),
    (by apply siteBound g 120 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stack_room g 96 8 (by decide) (by decide))),
    (by apply siteBound g 124 (by decide); simp),
    (by apply siteBound g 128 (by decide); simp),
    (by apply siteBound g 132 (by decide); simp)⟩

theorem check_beforeTimer (e : Loaded l a) :
    Fits os.profile (buffers a) (beforeTimer a) 13 := by
  have g := e.geometry
  refine ⟨?_,Nat.le_refl _⟩
  erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 136 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((pn_field a 368 (by decide) (by decide)).area g)),
    (by apply siteBound g 140 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((pn_field a 392 (by decide) (by decide)).area g)),
    (by apply siteBound g 144 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((pn_field a 376 (by decide) (by decide)).area g)),
    (by apply siteBound g 148 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((pn_field a 384 (by decide) (by decide)).area g)),
    (by apply siteBound g 152 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((pn_field a 40 (by decide) (by decide)).area g)),
    (by apply siteBound g 156 (by decide); simp),
    (by apply siteBound g 160 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((pn_field a 48 (by decide) (by decide)).area g)),
    (by apply siteBound g 164 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((pn_field a 56 (by decide) (by decide)).area g)),
    (by apply siteBound g 168 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((pn_field a 64 (by decide) (by decide)).area g)),
    (by apply siteBound g 172 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.connField 2296 (by decide) (by decide)).area g)),
    (by apply siteBound g 176 (by decide); simp),
    (by apply siteBound g 180 (by decide); simp),
    (by apply siteBound g 184 (by decide); simp)⟩

theorem check_epilogue (e : Loaded l a) :
    Fits os.profile (buffers a) (returnTrace (buffers a)) 7 := by
  have g := e.geometry
  refine ⟨?_,Nat.le_refl _⟩
  erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 188 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stack_room g 80 16 (by decide) (by decide))))),
    (by apply siteBound g 192 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stack_room g 64 16 (by decide) (by decide))))),
    (by apply siteBound g 196 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stack_room g 48 16 (by decide) (by decide))))),
    (by apply siteBound g 200 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stack_room g 32 16 (by decide) (by decide))))),
    (by apply siteBound g 204 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stack_room g 16 16 (by decide) (by decide))))),
    (by apply siteBound g 208 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stack_room g 0 16 (by decide) (by decide))))),
    (by apply siteBound g 212 (by decide); simp)⟩

end Quic.DiscardSpace.Machine.ARM64
