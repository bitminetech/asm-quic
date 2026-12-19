import Proofs.QuicDetectLossRISCV64SpaceCert
import Proofs.QuicDetectLossGeometry

noncomputable section
namespace Quic.DetectLoss.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.DetectLoss.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

variable {d : Children l}

theorem SpaceStart.context (h : SpaceStart a s) (e : Loaded l a) (z : SpaceEnv a d) :
    ∃ c : Space.RISCV64.Context, c.p = spaceCall a s ∧ c.mapping = mapping a s ∧
      c.stack = frame (buffers a) := by
  let p := buffers a
  let o := spaceCall a s
  have g := e.geometry
  have pc : o.pc = (d.load .space).actualEntry := (destination (bound_calls e d) .space).symm
  have w := h.writeGrant e
  obtain ⟨tr,rd,unmasked,_⟩ := e.loads s h.fixed (p.arg .linuxRV) 8
    ⟨by decide,g.arg_align e.stackAligned,.inr (.inr (g.stack_read g.arg_word))⟩
  refine ⟨⟨o,mapping a s,z.footprint,spaceScope p (d.load .space),
    z.ordinary s h.fixed,z.words s h.fixed,h.outputSeparate e z,h.pc,h.arg,h.out,h.link,
    frame p,h.sp,g.frame_align e.stackAligned,?_,?_,?_,?_,w.user,w.mstatus,w.translationMode,
    g.arg_align e.stackAligned,h.arg_align e,g.arg_valid,g.output_valid,?_,fun _ _ => trivial,fun _ _ => trivial,
    g.distinct,?_,?_,fun _ m => space_fetch_scope e z m,?_,.inl ⟨rfl, Nat.le_refl _, Nat.le_refl _⟩,
    ⟨a.physical _,tr,rd⟩,unmasked,(h.index e).symm,w⟩,rfl,rfl,rfl⟩
  · change Sail.BitVec.access (linkPC (buffers a) .space) 0 = 0#1
    unfold linkPC
    rw [buffer_entry e]
    exact address_aligned e _ (by decide)
  · exact (h.fixed.1 .misa (by unfold volatileReg; decide)).symm.trans z.misa
  · exact (h.fixed.1 .senvcfg (by unfold volatileReg; decide)).symm.trans z.supervisor
  · exact (h.fixed.1 .menvcfg (by unfold volatileReg; decide)).symm.trans z.machine
  · rw [pc];exact z.valid
  · rw [pc];exact g.output_separate z.stack
  · intro i member
    have step := (space_fetch_room member).1
    have entry : o.pc.toNat % 4 = 0 := space_aligned e
    apply halfword_aligned_of_toNat
    rw [BitVec.toNat_add,BitVec.toNat_ofNat]
    omega
  · rw [pc];exact z.fetch _ h.fixed

theorem SpaceStart.admit (h : SpaceStart a s) (e : Loaded l a) (z : SpaceEnv a d) :
    ∃ c : Space.RISCV64.Context, c.p = spaceCall a s ∧ c.mapping = mapping a s ∧
      c.stack = frame (buffers a) ∧ Space.RISCV64.Entry (d.load .space) (pnState c s) := by
  obtain ⟨c,call,map,stack⟩ := h.context e z
  refine ⟨c,call,map,stack,?_⟩
  constructor <;> simp only [pnState,call,map]
  · rfl
  · exact (destination (bound_calls e d) .space).symm
  · exact space_aligned e
  · change Space.Registered.validIndex (mappedBytes (mapping a s) ((buffers a).arg .linuxRV) 8)
    rw [h.index e];exact h.valid
  · exact (continuation_eq (bound_calls e d) .space).symm
  · exact h.linked e

end Quic.DetectLoss.Machine.RISCV64
