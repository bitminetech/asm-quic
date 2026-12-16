import Proofs.QuicConfirmX86Scope

namespace Quic.Confirm.Machine.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.Confirm.Registered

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
  firstTrace (buffers a) ++ (locateTrace (buffers a) ++ (pointTrace a ++ (submitTrace (buffers a))))

theorem lead_run (r : Ready l a z) :
    ∃ t, Steps (buffers a).entry (leadTrace a) a.initial t ∧ Submitted a t := by
  have e := r.loaded
  obtain ⟨s1,r1,h1⟩ := boot e
  obtain ⟨s2,r2,h2⟩ := locate_run e h1
  obtain ⟨s3,r3,h3⟩ := point_run e h2
  obtain ⟨s5,r5,h5⟩ := submit_run e r.targets h3
  unfold leadTrace
  exact ⟨s5,r1.append (r2.append (r3.append (r5))),h5⟩

theorem check_lead (e : Loaded l a) :
    Fits os.profile (buffers a) (leadTrace a) 12 := by
  have g := e.geometry
  refine ⟨?_,by change 12 ≤ 12;decide⟩
  erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 0 1 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stack_room g 64 8 (by decide) (by decide))),
    (by apply siteBound g 1 1 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stack_room g 56 8 (by decide) (by decide))),
    (by apply siteBound g 2 4 (by decide) (by decide); simp),
    (by apply siteBound g 6 3 (by decide) (by decide); simp),
    (by apply siteBound g 9 3 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)),
    (by apply siteBound g 12 3 (by decide) (by decide); simp),
    (by apply siteBound g 15 5 (by decide) (by decide); rw [List.forall_mem_cons,List.forall_mem_singleton]; exact ⟨Or.inl ((Input.connField (mem := bytes a.initial.mem) (p := buffers a) a.input 72 (by decide) (by decide)).area g),Or.inl ((Input.connField (mem := bytes a.initial.mem) (p := buffers a) a.input 72 (by decide) (by decide)).area g)⟩),
    (by apply siteBound g 20 3 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)),
    (by apply siteBound g 23 4 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (by simpa [frame] using stack_room g 0 8 (by decide) (by decide))),
    (by apply siteBound g 27 9 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stack_room g 8 8 (by decide) (by decide))),
    (by apply siteBound g 36 3 (by decide) (by decide); simp),
    (by apply siteBound g 39 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (child_scope g))⟩

theorem check_free (e : Loaded l a) :
    Fits os.profile (buffers a) (freeTrace a) 5 := by
  have g := e.geometry
  refine ⟨?_,by change 5 ≤ 5;decide⟩
  erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 44 7 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((Input.connField (mem := bytes a.initial.mem) (p := buffers a) a.input 2032 (by decide) (by decide)).area g)),
    (by apply siteBound g 51 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (stack_room g 32 8 (by decide) (by decide))),
    (by apply siteBound g 56 5 (by decide) (by decide); simp),
    (by apply siteBound g 61 3 (by decide) (by decide); simp),
    (by apply siteBound g 64 5 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (child_scope g))⟩

theorem check_clear (e : Loaded l a) :
    Fits os.profile (buffers a) (clearTrace a) 6 := by
  have g := e.geometry
  refine ⟨?_,by change 6 ≤ 6;decide⟩
  erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 69 11 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((Input.connField (mem := bytes a.initial.mem) (p := buffers a) a.input 2032 (by decide) (by decide)).area g)),
    (by apply siteBound g 80 2 (by decide) (by decide); simp),
    (by apply siteBound g 82 4 (by decide) (by decide); simp),
    (by apply siteBound g 86 1 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stack_room g 56 8 (by decide) (by decide))))),
    (by apply siteBound g 87 1 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read (stack_room g 64 8 (by decide) (by decide))))),
    (by apply siteBound g 88 1 (by decide) (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (returnRoom g)))⟩

end Quic.Confirm.Machine.X86_64
