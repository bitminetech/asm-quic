import Proofs.QuicRefLostRISCV64SpaceEvidence
import Proofs.QuicRefLostGeometry

noncomputable section
namespace Quic.RefLost.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



theorem SpaceEvidence.localWrite (ev : SpaceEvidence a s t) (e : Loaded l a) (h : SpaceStart a s) :
    bytes a t = putLocal (buffers a) (bytes a s) 0 (spaceWord a) := by
  have wr := storeBytes e (s := s) (v := (buffers a).arg .linuxRV) e.geometry.output_valid (h.outputScope e) 0 (spaceWord a) rfl
  refine Eq.trans (bytes_mem_congr (a := a) ?_) wr
  change t.mem = (patch (stage l.actualEntry 0 s) (a.physical ((buffers a).arg .linuxRV)) 8
    ((spaceWord a).setWidth 64)).mem
  rw [BitVec.setWidth_eq]
  exact ev.mem

structure SpaceFound (a : Invocation) (s : RAMMachine) : Prop extends Control a s where
  pc : AtSite a s (resumeOffset .space)
  connPtr : HasWord s 18 (connection a)
  refPtr : HasWord s 8 (frameRef a)
  stack : MemoryFrame ((buffers a).stackWrite .linuxRV).Contains (bytes a a.initial) (bytes a s)
  scratch : Scratch s
  result : getLocal (buffers a) (bytes a s) 0 = spaceWord a


theorem SpaceEvidence.fixed (ev : SpaceEvidence a s t) (e : Loaded l a) (h : SpaceStart a s) :
    CallFrame a t := by
  constructor
  · intro r outside
    have same := ev.keeps r (by intro eq;subst r;apply outside;unfold volatileReg;decide)
      (by intro eq;subst r;apply outside;unfold volatileReg;decide)
      (by intro eq;subst r;apply outside;unfold volatileReg;decide)
      (by intro eq;subst r;apply outside;unfold volatileReg;decide)
    exact (h.fixed.1 r outside).trans same.symm
  · intro i hi
    rw [ev.mem]
    exact (h.fixed.2 _ hi).trans ((patch_frame e s _ 8 (spaceWord a) (h.outputScope e)).2 _ hi)
  · intro i hi
    rw [ev.mem]
    exact (patch_frame e s _ 8 (spaceWord a) (h.outputScope e)).retains i (h.fixed.retains i hi)

theorem SpaceEvidence.scratch (ev : SpaceEvidence a s t) (h : SpaceStart a s) : Scratch t := by
  intro r member
  by_cases eq : r = .x12
  · subst r;exact ev.scratch12
  have bound : r ≠ .PC ∧ r ≠ .nextPC ∧ r ≠ .x10 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  rw [ev.keeps _ bound.1 bound.2.1 bound.2.2 eq]
  exact h.scratch _ member

theorem SpaceEvidence.found (ev : SpaceEvidence a s t) (e : Loaded l a) (h : SpaceStart a s) :
    SpaceFound a t := by
  have g := e.geometry
  have mem := ev.localWrite e h
  have spills := h.saved.put g 0 (by decide) (spaceWord a)
  have stack := h.stack.trans (local_frame g (bytes a s) 0 (by decide) (spaceWord a))
  have read := local_written g (bytes a s) 0 (by decide) (spaceWord a)
  rw [← mem] at spills stack read
  have wr := stack.weaken (more := mutable .linuxRV (buffers a)) fun _ => Or.inr
  refine ⟨⟨?_,ev.fixed e h,spills,wr⟩,ev.pc,?_,?_,stack,ev.scratch h,read⟩
  · exact (ev.keeps .x2 (by decide) (by decide) (by decide) (by decide)).trans h.sp
  · exact (ev.keeps .x18 (by decide) (by decide) (by decide) (by decide)).trans h.connPtr
  · exact (ev.keeps .x8 (by decide) (by decide) (by decide) (by decide)).trans h.refPtr

end Quic.RefLost.RISCV64
