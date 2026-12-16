import Proofs.QuicRefAckedX86Select
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l}

theorem prefixSafe (e : Loaded l a) :
    ∀ ev ∈ prefixTrace (buffers a) (frameRef a) (tag a), allowed os.profile (buffers a) ev := by
  intro ev hit
  have g := e.geometry
  simp only [prefixTrace,List.mem_append,List.mem_singleton] at hit
  rcases hit with (hit|rfl)|rfl
  · exact openSafe e _ hit
  · apply siteBound g 29 3 (by decide) (by decide)
    simp
  · exact callSafe g .find

theorem selectSafe (g : Geometry os.profile p) :
    ∀ ev ∈ selectTrace p, allowed os.profile p ev := by
  intro ev hit
  simp only [selectTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 37 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    refine Or.inr (Or.inr (g.stack_read ?_))
    have fit := frameScope g 0 8 (by decide) (by decide)
    simpa [slot] using fit
  · apply siteBound g 41 3 (by decide) (by decide)
    simp
  · apply siteBound g 44 2 (by decide) (by decide)
    simp

theorem miss_run (e : Loaded l a) (z : FindEnv a d) (targets : Targets (buffers a))
    (tracked : tag a = 2 ∨ tag a = 7) (miss : answer a = 0) :
    let p := buffers a
    ∃ s u t, Steps p.entry (prefixTrace p (frameRef a) (tag a)) a.initial s ∧
      Launched a .find s ∧ FindRun (d.load .find) s (lookupTrace a) u ∧
      (lookupTrace a).length ≤ 21 ∧
      RefStream.Registered.Footprint os.profile (lookupKey a) p.extent ∧
      Steps p.entry (selectTrace p ++ returnTrace p) u t ∧
      Returned a t ∧ View p (arena a t) (arena a a.initial) ∧
      Result p.extent (input a).toNat (arena a a.initial) a.input.offsets [] (arena a a.initial) := by
  obtain ⟨s,path,start⟩ := prefix_run e targets tracked
  obtain ⟨es,u,run⟩ := start.total e z
  obtain ⟨ev,events,len,safe⟩ := run.evidence e start
  subst es
  obtain ⟨v,branch,h,pc⟩ := select_run e targets (ev.found e start)
  rw [if_pos miss] at pc
  obtain ⟨t,tail,abi,mem⟩ := return_run e targets h.toControl pc
  refine ⟨s,u,t,path,start.toLaunched,run,len,safe,branch.append tail,abi,?_,?_⟩
  · unfold arena
    rw [mem]
    exact keep_state h.stack e.geometry.stateValid fun v st wr => e.geometry.stateApart v st (stack_in wr)
  · unfold tag at tracked
    unfold answer at miss
    simp only [Result,action,if_pos tracked,if_pos miss]
    exact ⟨trivial,trivial⟩

end Quic.RefAcked.X86_64
