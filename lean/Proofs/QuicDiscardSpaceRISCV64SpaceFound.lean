import Proofs.QuicDiscardSpaceRISCV64Locals
import Proofs.QuicDiscardSpaceRISCV64SpaceEvidence
import Proofs.QuicDiscardSpaceGeometry

noncomputable section
namespace Quic.DiscardSpace.Machine.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DiscardSpace.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}



theorem SpaceEvidence.localWrite (ev : SpaceEvidence a s t) (e : Loaded l a) (h : SpaceStart a s) :
    bytes a t = putLocal (buffers a) (bytes a s) 0 (spaceResult a) := by
  unfold putLocal
  rw [← local_arg]
  have wr := storeBytes e (s := s) (v := (buffers a).arg .linuxRV) e.geometry.arg_valid (h.outputScope e) 8 (spaceResult a) rfl
  refine Eq.trans (bytes_mem_congr (a := a) ?_) wr
  change t.mem = (patch (stage l.actualEntry 0 s) (a.physical ((buffers a).arg .linuxRV)) 8
    ((spaceResult a).setWidth 64)).mem
  rw [BitVec.setWidth_eq]
  exact ev.mem

structure AfterSpace (a : Invocation) (s : RAMMachine) : Prop extends Control a s where
  pc : s.regs.get? .PC = some (address (buffers a).entry 46)
  base : HasWord s 25 ((buffers a).state)
  request : HasWord s 18 ((buffers a).request)
  connPtr : HasWord s 9 (connection a)
  scratch : Scratch s
  view : View (buffers a) (arena a s) (arena a a.initial)

structure SpaceFound (a : Invocation) (s : RAMMachine) : Prop
    extends AfterSpace a s where
  success : HasWord s 10 0
  result : getLocal (buffers a) (bytes a s) 0 = spaceResult a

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
    exact (h.fixed.2 _ hi).trans ((patch_frame e s _ 8 (spaceResult a) (h.outputScope e)).2 _ hi)
  · intro i hi
    rw [ev.mem]
    exact (patch_frame e s _ 8 (spaceResult a) (h.outputScope e)).retains i (h.fixed.retains i hi)

theorem SpaceEvidence.scratch (ev : SpaceEvidence a s t) (h : SpaceStart a s) : Scratch t := by
  intro r member
  by_cases eq : r = .x12
  · subst r;exact ev.scratch12
  have bound : r ≠ .PC ∧ r ≠ .nextPC ∧ r ≠ .x10 := by
    simp only [List.mem_cons,List.not_mem_nil,or_false] at member
    rcases member with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide
  rw [ev.keeps _ bound.1 bound.2.1 bound.2.2 eq]
  exact h.scratch _ member

theorem SpaceEvidence.found (ev : SpaceEvidence a s t) (e : Loaded l a) (h : SpaceStart a s) :
    SpaceFound a t := by
  have g := e.geometry
  have mem := ev.localWrite e h
  have spills := h.saved.put g 0 (by decide) (spaceResult a)
  have stack := local_frame g (bytes a s) 0 (by decide) (spaceResult a)
  have read := local_written g (bytes a s) 0 (by decide) (spaceResult a)
  rw [← mem] at spills stack read
  have wr := h.writes.trans (stack.weaken fun _ => Or.inr)
  have view : View (buffers a) (arena a t) (arena a s) :=
    stack.state g
  exact ⟨⟨⟨(ev.keeps .x2 (by decide) (by decide) (by decide) (by decide)).trans h.sp,ev.fixed e h,spills,wr⟩,ev.pc,
    (ev.keeps .x25 (by decide) (by decide) (by decide) (by decide)).trans h.base,
    (ev.keeps .x18 (by decide) (by decide) (by decide) (by decide)).trans h.request,
    (ev.keeps .x9 (by decide) (by decide) (by decide) (by decide)).trans h.connPtr,
    ev.scratch h,view.trans h.view⟩,ev.success,read⟩

end Quic.DiscardSpace.Machine.RISCV64
