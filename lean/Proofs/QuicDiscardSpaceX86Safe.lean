import Proofs.QuicDiscardSpaceX86Scope
import Proofs.QuicDiscardSpaceGeometry

namespace Quic.DiscardSpace.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DiscardSpace.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.HeapFree.X86_64 (ambient)



theorem check_beforeSpace (e : Loaded l a) :
    Fits os.profile (buffers a) (beforeSpace (buffers a)) 14 := by
  have g := e.geometry
  refine ⟨?_,Nat.le_refl _⟩
  erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 0 1 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stack_room g 96 8 (by decide) (by decide))),
    (by apply siteBound g 1 1 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stack_room g 88 8 (by decide) (by decide))),
    (by apply siteBound g 2 2 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stack_room g 80 8 (by decide) (by decide))),
    (by apply siteBound g 4 2 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stack_room g 72 8 (by decide) (by decide))),
    (by apply siteBound g 6 2 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stack_room g 64 8 (by decide) (by decide))),
    (by apply siteBound g 8 2 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stack_room g 56 8 (by decide) (by decide))),
    (by apply siteBound g 10 4 (by decide) (by decide); simp),
    (by apply siteBound g 14 3 (by decide) (by decide); simp),
    (by apply siteBound g 17 3 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inl ⟨Nat.le_refl _,Nat.add_le_add_left (by decide : 8 ≤ 16) _⟩)),
    (by apply siteBound g 20 3 (by decide) (by decide); simp),
    (by apply siteBound g 23 3 (by decide) (by decide); simp),
    (by apply siteBound g 26 4 (by decide) (by decide); simp),
    (by apply siteBound g 30 5 (by decide) (by decide); simp),
    (by apply siteBound g 35 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (child_scope g))⟩

theorem check_afterSpace (e : Loaded l a) :
    Fits os.profile (buffers a) (afterSpace a) 4 := by
  have g := e.geometry
  refine ⟨?_,Nat.le_refl _⟩
  erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 40 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stack_room g 32 8 (by decide) (by decide))))),
    (by apply siteBound g 45 3 (by decide) (by decide); simp),
    (by apply siteBound g 48 8 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((flag_field a).area g)),
    (by apply siteBound g 56 6 (by decide) (by decide); simp)⟩

theorem check_mark (e : Loaded l a) :
    Fits os.profile (buffers a) (markTrace (buffers a) (pn a) ++ [callEvent (buffers a) .records]) 4 := by
  have g := e.geometry
  refine ⟨?_,Nat.le_refl _⟩
  erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 62 8 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((flag_field a).area g)),
    (by apply siteBound g 70 3 (by decide) (by decide); simp),
    (by apply siteBound g 73 3 (by decide) (by decide); simp),
    (by apply siteBound g 76 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (child_scope g))⟩

theorem check_send (e : Loaded l a) :
    Fits os.profile (buffers a) (freeSetup (buffers a) (pn a) .send ++ [callEvent (buffers a) .tx]) 5 := by
  have g := e.geometry
  refine ⟨?_,Nat.le_refl _⟩
  erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 81 8 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((pn_field a 368 (by decide) (by decide)).area g)),
    (by apply siteBound g 89 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stack_room g 32 8 (by decide) (by decide))),
    (by apply siteBound g 94 5 (by decide) (by decide); simp),
    (by apply siteBound g 99 3 (by decide) (by decide); simp),
    (by apply siteBound g 102 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (child_scope g))⟩

theorem check_receive (e : Loaded l a) :
    Fits os.profile (buffers a) (freeSetup (buffers a) (pn a) .receive ++ [callEvent (buffers a) .rx]) 5 := by
  have g := e.geometry
  refine ⟨?_,Nat.le_refl _⟩
  erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 107 8 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((pn_field a 392 (by decide) (by decide)).area g)),
    (by apply siteBound g 115 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stack_room g 32 8 (by decide) (by decide))),
    (by apply siteBound g 120 5 (by decide) (by decide); simp),
    (by apply siteBound g 125 3 (by decide) (by decide); simp),
    (by apply siteBound g 128 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (child_scope g))⟩

theorem check_beforeTimer (e : Loaded l a) :
    Fits os.profile (buffers a) (beforeTimer a) 12 := by
  have g := e.geometry
  refine ⟨?_,Nat.le_refl _⟩
  erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 133 12 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((pn_field a 368 (by decide) (by decide)).area g)),
    (by apply siteBound g 145 12 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((pn_field a 392 (by decide) (by decide)).area g)),
    (by apply siteBound g 157 12 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((pn_field a 376 (by decide) (by decide)).area g)),
    (by apply siteBound g 169 12 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((pn_field a 384 (by decide) (by decide)).area g)),
    (by apply siteBound g 181 9 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((pn_field a 40 (by decide) (by decide)).area g)),
    (by apply siteBound g 190 9 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((pn_field a 48 (by decide) (by decide)).area g)),
    (by apply siteBound g 199 9 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((pn_field a 56 (by decide) (by decide)).area g)),
    (by apply siteBound g 208 9 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((pn_field a 64 (by decide) (by decide)).area g)),
    (by apply siteBound g 217 11 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((a.input.connField 2296 (by decide) (by decide)).area g)),
    (by apply siteBound g 228 3 (by decide) (by decide); simp),
    (by apply siteBound g 231 7 (by decide) (by decide); simp),
    (by apply siteBound g 238 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (child_scope g))⟩

theorem check_epilogue (e : Loaded l a) :
    Fits os.profile (buffers a) (returnTrace (buffers a)) 8 := by
  have g := e.geometry
  refine ⟨?_,Nat.le_refl _⟩
  erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 243 4 (by decide) (by decide); simp),
    (by apply siteBound g 247 2 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stack_room g 56 8 (by decide) (by decide))))),
    (by apply siteBound g 249 2 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stack_room g 64 8 (by decide) (by decide))))),
    (by apply siteBound g 251 2 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stack_room g 72 8 (by decide) (by decide))))),
    (by apply siteBound g 253 2 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stack_room g 80 8 (by decide) (by decide))))),
    (by apply siteBound g 255 1 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stack_room g 88 8 (by decide) (by decide))))),
    (by apply siteBound g 256 1 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stack_room g 96 8 (by decide) (by decide))))),
    (by apply siteBound g 257 1 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (returnRoom g)))⟩

end Quic.DiscardSpace.Machine.X86_64
