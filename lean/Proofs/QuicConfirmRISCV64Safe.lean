import Proofs.QuicConfirmRISCV64Scope

noncomputable section
namespace Quic.Confirm.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.Confirm.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false


variable {a : Invocation} {l : Load .linuxRV} {d : Children l} {s t : RAMMachine}

variable {z : Deployment l a}

def leadTrace (a : Invocation) :=
  firstTrace (buffers a) ++ (locateTrace (buffers a) ++ (pointTrace (buffers a) ++ (stageTrace a ++ (submitTrace a))))

theorem lead_run (r : Ready l a z) :
    ∃ t, Steps (buffers a).entry (leadTrace a) a.initial t ∧ Submitted a t := by
  have e := r.loaded
  obtain ⟨s1,r1,h1⟩ := boot e r.present
  obtain ⟨s2,r2,h2⟩ := locate_run e h1
  obtain ⟨s3,r3,h3⟩ := point_run e h2
  obtain ⟨s4,r4,h4⟩ := stage_run e h3
  obtain ⟨s5,r5,h5⟩ := submit_run e h4
  unfold leadTrace
  exact ⟨s5,r1.append (r2.append (r3.append (r4.append r5))),h5⟩

theorem check_lead (e : Loaded l a) :
    Fits .linuxRV (buffers a) (leadTrace a) 22 := by
  have g := e.geometry
  refine ⟨?_,by change 22 ≤ 22;decide⟩
  erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 0 (by decide); simp),
    (by apply siteBound g 2 (by decide); rw [List.forall_mem_singleton]; exact Or.inr ((stackFit g (d := 0) (by decide)).1)),
    (by apply siteBound g 4 (by decide); rw [List.forall_mem_singleton]; exact Or.inr ((stackFit g (d := 8) (by decide)).1)),
    (by apply siteBound g 6 (by decide); rw [List.forall_mem_singleton]; exact Or.inr ((stackFit g (d := 16) (by decide)).1)),
    (by apply siteBound g 8 (by decide); rw [List.forall_mem_singleton]; exact Or.inr ((stackFit g (d := 24) (by decide)).1)),
    (by apply siteBound g 10 (by decide); rw [List.forall_mem_singleton]; exact Or.inr ((stackFit g (d := 32) (by decide)).1)),
    (by apply siteBound g 12 (by decide); rw [List.forall_mem_singleton]; exact Or.inr ((stackFit g (d := 40) (by decide)).1)),
    (by apply siteBound g 14 (by decide); rw [List.forall_mem_singleton]; exact Or.inr ((stackFit g (d := 48) (by decide)).1)),
    (by apply siteBound g 16 (by decide); rw [List.forall_mem_singleton]; exact Or.inr ((stackFit g (d := 56) (by decide)).1)),
    (by apply siteBound g 18 (by decide); rw [List.forall_mem_singleton]; exact Or.inr ((stackFit g (d := 64) (by decide)).1)),
    (by apply siteBound g 20 (by decide); rw [List.forall_mem_singleton]; exact Or.inr ((stackFit g (d := 72) (by decide)).1)),
    (by apply siteBound g 22 (by decide); simp),
    (by apply siteBound g 24 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inl ⟨Nat.le_refl _,Nat.le_refl _⟩)),
    (by apply siteBound g 26 (by decide); rw [List.forall_mem_singleton]; exact Or.inr ((stackFit g (d := 112) (by decide)).1)),
    (by apply siteBound g 28 (by decide); simp),
    (by apply siteBound g 30 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((Input.connField (mem := bytes a a.initial) (p := buffers a) a.input 72 (by decide) (by decide)).area g)),
    (by apply siteBound g 34 (by decide); simp),
    (by apply siteBound g 38 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((Input.connField (mem := bytes a a.initial) (p := buffers a) a.input 72 (by decide) (by decide)).area g)),
    (by apply siteBound g 42 (by decide); simp),
    (by apply siteBound g 44 (by decide); rw [List.forall_mem_singleton]; exact Or.inr ((stackFit g (d := 120) (by decide)).1)),
    (by apply siteBound g 46 (by decide); simp),
    (by apply siteBound g 48 (by decide); simp)⟩

theorem check_free (e : Loaded l a) :
    Fits .linuxRV (buffers a) (freeTrace a) 5 := by
  have g := e.geometry
  refine ⟨?_,by change 5 ≤ 5;decide⟩
  erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 52 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((Input.connField (mem := bytes a a.initial) (p := buffers a) a.input 2032 (by decide) (by decide)).area g)),
    (by apply siteBound g 56 (by decide); rw [List.forall_mem_singleton]; exact Or.inr ((stackFit g (d := 112) (by decide)).1)),
    (by apply siteBound g 58 (by decide); simp),
    (by apply siteBound g 60 (by decide); simp),
    (by apply siteBound g 62 (by decide); simp)⟩

theorem check_clear (e : Loaded l a) :
    Fits .linuxRV (buffers a) (clearTrace a) 14 := by
  have g := e.geometry
  refine ⟨?_,by change 14 ≤ 14;decide⟩
  erw [List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_cons,List.forall_mem_singleton]
  exact ⟨(by apply siteBound g 66 (by decide); rw [List.forall_mem_singleton]; exact Or.inl ((Input.connField (mem := bytes a a.initial) (p := buffers a) a.input 2032 (by decide) (by decide)).area g)),
    (by apply siteBound g 70 (by decide); simp),
    (by apply siteBound g 72 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read ((stackFit g (d := 0) (by decide)).1)))),
    (by apply siteBound g 74 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read ((stackFit g (d := 8) (by decide)).1)))),
    (by apply siteBound g 76 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read ((stackFit g (d := 16) (by decide)).1)))),
    (by apply siteBound g 78 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read ((stackFit g (d := 24) (by decide)).1)))),
    (by apply siteBound g 80 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read ((stackFit g (d := 32) (by decide)).1)))),
    (by apply siteBound g 82 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read ((stackFit g (d := 40) (by decide)).1)))),
    (by apply siteBound g 84 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read ((stackFit g (d := 48) (by decide)).1)))),
    (by apply siteBound g 86 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read ((stackFit g (d := 56) (by decide)).1)))),
    (by apply siteBound g 88 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read ((stackFit g (d := 64) (by decide)).1)))),
    (by apply siteBound g 90 (by decide); rw [List.forall_mem_singleton]; exact Or.inr (.inr (g.stack_read ((stackFit g (d := 72) (by decide)).1)))),
    (by apply siteBound g 92 (by decide); simp),
    lastEvent g (by rw [buffer_entry e];exact e.codeAligned)⟩

end Quic.Confirm.Machine.RISCV64
