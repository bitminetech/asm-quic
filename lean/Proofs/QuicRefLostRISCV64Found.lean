import Proofs.QuicRefLostRISCV64Locals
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




structure Found (a : Invocation) (s : RAMMachine) : Prop extends Control a s where
  pc : AtSite a s (resumeOffset .find)
  base : HasWord s 9 ((buffers a).state)
  refPtr : HasWord s 8 (frameRef a)
  stack : MemoryFrame ((buffers a).stackWrite .linuxRV).Contains (bytes a a.initial) (bytes a s)
  scratch : Scratch s
  result : getLocal (buffers a) (bytes a s) 0 = answer a


theorem FindEvidence.fixed (ev : FindEvidence a s t) (e : Loaded l a) (h : FindStart a s) :
    CallFrame a t := by
  constructor
  · intro r outside
    have same := ev.keeps r (by intro eq;subst r;apply outside;unfold volatileReg;decide)
      (by intro eq;subst r;apply outside;unfold volatileReg;decide)
      (by intro eq;subst r;apply outside;unfold volatileReg;decide)
      (by intro eq;subst r;apply outside;unfold volatileReg;decide)
      (by intro eq;subst r;apply outside;unfold volatileReg;decide)
      (by intro eq;subst r;apply outside;unfold volatileReg;decide)
      (by intro eq;subst r;apply outside;unfold volatileReg;decide)
    exact (h.fixed.1 r outside).trans same.symm
  · intro i hi
    rw [ev.mem]
    exact (h.fixed.2 _ hi).trans ((patch_frame e s _ 8 (answer a) (h.outputScope e)).2 _ hi)
  · intro i hi
    rw [ev.mem]
    exact (patch_frame e s _ 8 (answer a) (h.outputScope e)).retains i (h.fixed.retains i hi)

theorem FindEvidence.scratch (ev : FindEvidence a s t) (h : FindStart a s) : Scratch t := by
  intro r member
  have bound : r ≠ .PC ∧ r ≠ .nextPC ∧ r ≠ .x5 ∧ r ≠ .x6 ∧ r ≠ .x7 ∧ r ≠ .x10 ∧ r ≠ .x11 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  obtain ⟨a1,a2,a3,a4,a5,a6,a7⟩ := bound
  rw [ev.keeps _ a1 a2 a3 a4 a5 a6 a7]
  exact h.scratch _ member

theorem FindEvidence.mask (ev : FindEvidence a s t) {mask : Address} (held : HasWord s 19 mask) :
    HasWord t 19 mask := by
  exact (ev.keeps .x19 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans held

theorem FindEvidence.found (ev : FindEvidence a s t) (e : Loaded l a) (h : FindStart a s) :
    Found a t := by
  have g := e.geometry
  have mem := ev.localWrite e h
  have spills := h.saved.put g 0 (by decide) (answer a)
  have stack := h.stack.trans (local_frame g (bytes a s) 0 (by decide) (answer a))
  have read := local_written g (bytes a s) 0 (by decide) (answer a)
  rw [← mem] at spills stack read
  have wr := stack.weaken (more := mutable .linuxRV (buffers a)) fun _ => Or.inr
  refine ⟨⟨?_,ev.fixed e h,spills,wr⟩,ev.pc,?_,?_,stack,ev.scratch h,read⟩
  · exact (ev.keeps .x2 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.sp
  · exact (ev.keeps .x9 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.base
  · exact (ev.keeps .x8 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)).trans h.refPtr

end Quic.RefLost.RISCV64
