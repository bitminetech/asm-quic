import Proofs.QuicHandshakeCompleteARM64Scope

namespace Quic.HandshakeComplete.Machine.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false


variable {os : OS} {a : Invocation os} {l : Load os.profile} {d : Children l} {s t : State}

variable {z : Deployment l a}

def leadTrace (a : Invocation os) :=
  firstTrace (buffers a) ++ (locateTrace (buffers a) ++ (pointTrace a ++ (testTrace a ++ (activateTrace a))))

theorem lead_run (r : Ready l a z) :
    ∃ t, Steps (buffers a).entry (leadTrace a) a.initial t ∧ Routing a t := by
  have e := r.loaded
  obtain ⟨s1,r1,h1⟩ := boot e
  obtain ⟨s2,r2,h2⟩ := locate_run e h1
  obtain ⟨s3,r3,h3⟩ := point_run e h2
  obtain ⟨s5,r5,h5⟩ := test_run e h3
  obtain ⟨s6,r6,h6⟩ := activate_run e h5
  unfold leadTrace
  exact ⟨s6,r1.append (r2.append (r3.append (r5.append r6))),h6⟩

theorem check_lead (e : Loaded l a) :
    Fits os.profile (buffers a) (leadTrace a) 22 := by
  have g := e.geometry
  have tls : Field (buffers a) (tlsPtr a) (tlsOffset (arena a a.initial) (index a)) :=
    tls_field (mem := bytes a.initial.mem) (p := buffers a) a.input
  by_cases srv : Server a
  · simp only [leadTrace,activateTrace,selectTrace,if_pos srv]
    refine ⟨?_,by change 22 ≤ 22;decide⟩
    erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨(by apply siteBound g 0 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stack_room g 0 16 (by decide) (by decide))),
      (by apply siteBound g 4 (by decide); simp),
      (by apply siteBound g 8 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stack_room g 16 16 (by decide) (by decide))),
      (by apply siteBound g 12 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stack_room g 32 16 (by decide) (by decide))),
      (by apply siteBound g 16 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stack_room g 48 16 (by decide) (by decide))),
      (by apply siteBound g 20 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)),
      (by apply siteBound g 24 (by decide); simp),
      (by apply siteBound g 28 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((conn_field a 2032 (by decide) (by decide)).area g)),
      (by apply siteBound g 32 (by decide); simp),
      (by apply siteBound g 36 (by decide); simp),
      (by apply siteBound g 40 (by decide); rw [List.forall_mem_singleton]; exact Or.inl (tls.area g)),
      (by apply siteBound g 44 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((conn_field a 72 (by decide) (by decide)).area g)),
      (by apply siteBound g 48 (by decide); simp),
      (by apply siteBound g 52 (by decide); simp),
      (by apply siteBound g 56 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((conn_field a 16 (by decide) (by decide)).area g)),
      (by apply siteBound g 60 (by decide); simp),
      (by apply siteBound g 64 (by decide); simp),
      (by apply siteBound g 68 (by decide); simp),
      (by apply siteBound g 72 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((conn_field a 72 (by decide) (by decide)).area g)),
      (by apply siteBound g 76 (by decide); simp),
      (by apply siteBound g 80 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((conn_field a 8 (by decide) (by decide)).area g)),
      (by apply siteBound g 84 (by decide); simp)⟩
  · simp only [leadTrace,activateTrace,selectTrace,if_neg srv]
    refine ⟨?_,by change 20 ≤ 22;decide⟩
    erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨(by apply siteBound g 0 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stack_room g 0 16 (by decide) (by decide))),
      (by apply siteBound g 4 (by decide); simp),
      (by apply siteBound g 8 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stack_room g 16 16 (by decide) (by decide))),
      (by apply siteBound g 12 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stack_room g 32 16 (by decide) (by decide))),
      (by apply siteBound g 16 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stack_room g 48 16 (by decide) (by decide))),
      (by apply siteBound g 20 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)),
      (by apply siteBound g 24 (by decide); simp),
      (by apply siteBound g 28 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((conn_field a 2032 (by decide) (by decide)).area g)),
      (by apply siteBound g 32 (by decide); simp),
      (by apply siteBound g 36 (by decide); simp),
      (by apply siteBound g 40 (by decide); rw [List.forall_mem_singleton]; exact Or.inl (tls.area g)),
      (by apply siteBound g 44 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((conn_field a 72 (by decide) (by decide)).area g)),
      (by apply siteBound g 48 (by decide); simp),
      (by apply siteBound g 52 (by decide); simp),
      (by apply siteBound g 56 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((conn_field a 16 (by decide) (by decide)).area g)),
      (by apply siteBound g 60 (by decide); simp),
      (by apply siteBound g 72 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((conn_field a 72 (by decide) (by decide)).area g)),
      (by apply siteBound g 76 (by decide); simp),
      (by apply siteBound g 80 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((conn_field a 8 (by decide) (by decide)).area g)),
      (by apply siteBound g 84 (by decide); simp)⟩

theorem check_submit (e : Loaded l a) :
    Fits os.profile (buffers a) (submitTrace (buffers a)) 4 := by
  have g := e.geometry
  refine ⟨?_,by change 4 ≤ 4;decide⟩
  erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 88 (by decide); simp),
    (by apply siteBound g 92 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stack_room g 96 16 (by decide) (by decide))),
    (by apply siteBound g 96 (by decide); simp),
    (by apply siteBound g 100 (by decide); simp)⟩

theorem check_finish (e : Loaded l a) :
    Fits os.profile (buffers a) (finishTrace (buffers a)) 6 := by
  have g := e.geometry
  refine ⟨?_,by change 6 ≤ 6;decide⟩
  erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 104 (by decide); simp),
    (by apply siteBound g 108 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stack_room g 48 16 (by decide) (by decide))))),
    (by apply siteBound g 112 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stack_room g 32 16 (by decide) (by decide))))),
    (by apply siteBound g 116 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stack_room g 16 16 (by decide) (by decide))))),
    (by apply siteBound g 120 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stack_room g 0 16 (by decide) (by decide))))),
    (by apply siteBound g 124 (by decide); simp)⟩

end Quic.HandshakeComplete.Machine.ARM64
