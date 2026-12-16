import Proofs.QuicHandshakeCompleteX86Scope

namespace Quic.HandshakeComplete.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.HandshakeComplete.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

open Quic.HeapFree.X86_64 (ambient)

variable {os : OS} {a : Invocation os} {l : Load os.profile} {d : Children l} {s t : Cpu}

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
    Fits os.profile (buffers a) (leadTrace a) 13 := by
  have g := e.geometry
  have tls : Field (buffers a) (tlsPtr a) (tlsOffset (arena a a.initial) (index a)) :=
    tls_field (mem := bytes a.initial.mem) (p := buffers a) a.input
  by_cases srv : Server a
  · simp only [leadTrace,activateTrace,selectTrace,if_pos srv]
    refine ⟨?_,by change 13 ≤ 13;decide⟩
    erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨(by apply siteBound g 0 1 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stack_room g 48 8 (by decide) (by decide))),
      (by apply siteBound g 1 1 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stack_room g 40 8 (by decide) (by decide))),
      (by apply siteBound g 2 4 (by decide) (by decide); simp),
      (by apply siteBound g 6 3 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)),
      (by apply siteBound g 9 3 (by decide) (by decide); simp),
      (by apply siteBound g 12 7 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((conn_field a 2032 (by decide) (by decide)).area g)),
      (by apply siteBound g 19 3 (by decide) (by decide); simp),
      (by apply siteBound g 22 8 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl (tls.area g)),
      (by apply siteBound g 30 5 (by decide) (by decide); rw [List.forall_mem_cons,List.forall_mem_singleton]; exact ⟨Or.inl ((conn_field a 72 (by decide) (by decide)).area g),Or.inl ((conn_field a 72 (by decide) (by decide)).area g)⟩),
      (by apply siteBound g 35 8 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((conn_field a 8 (by decide) (by decide)).area g)),
      (by apply siteBound g 43 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((conn_field a 16 (by decide) (by decide)).area g)),
      (by apply siteBound g 48 2 (by decide) (by decide); simp),
      (by apply siteBound g 50 5 (by decide) (by decide); rw [List.forall_mem_cons,List.forall_mem_singleton]; exact ⟨Or.inl ((conn_field a 72 (by decide) (by decide)).area g),Or.inl ((conn_field a 72 (by decide) (by decide)).area g)⟩)⟩
  · simp only [leadTrace,activateTrace,selectTrace,if_neg srv]
    refine ⟨?_,by change 12 ≤ 13;decide⟩
    erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
    exact ⟨(by apply siteBound g 0 1 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stack_room g 48 8 (by decide) (by decide))),
      (by apply siteBound g 1 1 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stack_room g 40 8 (by decide) (by decide))),
      (by apply siteBound g 2 4 (by decide) (by decide); simp),
      (by apply siteBound g 6 3 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)),
      (by apply siteBound g 9 3 (by decide) (by decide); simp),
      (by apply siteBound g 12 7 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((conn_field a 2032 (by decide) (by decide)).area g)),
      (by apply siteBound g 19 3 (by decide) (by decide); simp),
      (by apply siteBound g 22 8 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl (tls.area g)),
      (by apply siteBound g 30 5 (by decide) (by decide); rw [List.forall_mem_cons,List.forall_mem_singleton]; exact ⟨Or.inl ((conn_field a 72 (by decide) (by decide)).area g),Or.inl ((conn_field a 72 (by decide) (by decide)).area g)⟩),
      (by apply siteBound g 35 8 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((conn_field a 8 (by decide) (by decide)).area g)),
      (by apply siteBound g 43 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((conn_field a 16 (by decide) (by decide)).area g)),
      (by apply siteBound g 48 2 (by decide) (by decide); simp)⟩

theorem check_submit (e : Loaded l a) :
    Fits os.profile (buffers a) (submitTrace (buffers a)) 5 := by
  have g := e.geometry
  refine ⟨?_,by change 5 ≤ 5;decide⟩
  erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 55 3 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)),
    (by apply siteBound g 58 4 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (by simpa [frame] using stack_room g 0 8 (by decide) (by decide))),
    (by apply siteBound g 62 9 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stack_room g 8 8 (by decide) (by decide))),
    (by apply siteBound g 71 3 (by decide) (by decide); simp),
    (by apply siteBound g 74 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (child_scope g))⟩

theorem check_finish (e : Loaded l a) :
    Fits os.profile (buffers a) (finishTrace (buffers a)) 5 := by
  have g := e.geometry
  refine ⟨?_,by change 5 ≤ 5;decide⟩
  erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 79 2 (by decide) (by decide); simp),
    (by apply siteBound g 81 4 (by decide) (by decide); simp),
    (by apply siteBound g 85 1 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stack_room g 40 8 (by decide) (by decide))))),
    (by apply siteBound g 86 1 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stack_room g 48 8 (by decide) (by decide))))),
    (by apply siteBound g 87 1 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (returnRoom g)))⟩

end Quic.HandshakeComplete.Machine.X86_64
