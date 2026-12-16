import Proofs.QuicRefAckedRISCV64Select
import Proofs.QuicRefAckedGeometry

noncomputable section
namespace Quic.RefAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




variable {d : Children l}

theorem prefixSafe (e : Loaded l a) :
    ∀ ev ∈ prefixTrace (buffers a) (frameRef a) (tag a), allowed .linuxRV (buffers a) ev := by
  intro ev hit
  have g := e.geometry
  simp only [prefixTrace,List.mem_append,List.mem_singleton] at hit
  rcases hit with (hit|rfl)|rfl
  · exact openSafe e _ hit
  · apply siteBound g 44 (by decide)
    simp
  · exact callSafe g .find

theorem selectSafe (g : Geometry .linuxRV p) :
    ∀ ev ∈ selectTrace p, allowed .linuxRV p ev := by
  intro ev hit
  simp only [selectTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · apply siteBound g 50 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    refine Or.inr (Or.inr (g.stack_read ?_))
    exact frameScope g 80 8 (by decide) (by decide)
  · apply siteBound g 52 (by decide)
    simp

theorem miss_run (e : Loaded l a) (z : FindEnv a d) (scratch : Scratch a.initial)
    (tracked : tag a = 2 ∨ tag a = 7) (miss : answer a = 0) :
    let p := buffers a
    ∃ s u t, Steps p.entry (prefixTrace p (frameRef a) (tag a)) a.initial s ∧
      Launched a .find s ∧ FindRun a (d.load .find) s (lookupTrace a) u ∧
      (lookupTrace a).length ≤ 21 ∧
      RefStream.Registered.Footprint .linuxRV (lookupKey a) p.extent ∧
      Steps p.entry (selectTrace p ++ returnTrace p) u t ∧
      Returned a t ∧ View p (arena a t) (arena a a.initial) ∧
      Result p.extent (input a).toNat (arena a a.initial) a.input.offsets [] (arena a a.initial) := by
  obtain ⟨s,path,start⟩ := prefix_run e scratch tracked
  obtain ⟨es,u,run⟩ := start.total e z
  obtain ⟨ev,events,len,safe⟩ := run.evidence e start
  subst es
  obtain ⟨v,branch,h,pc⟩ := select_run e (ev.found e start)
  rw [if_pos miss] at pc
  obtain ⟨t,tail,abi,mem⟩ := return_run e h.toControl pc h.scratch.temps
  refine ⟨s,u,t,path,start.toLaunched,run,len,safe,branch.append tail,abi,?_,?_⟩
  · unfold arena
    rw [mem]
    exact h.stack.state e.geometry
  · unfold tag at tracked
    unfold answer at miss
    simp only [Result,action,if_pos tracked,if_pos miss]
    exact ⟨trivial,trivial⟩

end Quic.RefAcked.RISCV64
