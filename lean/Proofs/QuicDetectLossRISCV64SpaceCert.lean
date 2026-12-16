import Proofs.QuicDetectLossRISCV64SpaceCode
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

open Quic.RISCV64.WordRAM

def spaceCall (a : Invocation) (s : RAMMachine) : Space.RISCV64.CallState :=
  let p := buffers a
  ⟨s,childEntry p .space,p.arg .linuxRV,p.output .linuxRV,
    a.physical (p.output .linuxRV),space a,linkPC p .space⟩

theorem spaceCall_eq (e : Loaded l a) (d : Children l) (s : RAMMachine) :
    spaceCall a s = pnCall a (d.load .space) s := by
  unfold spaceCall pnCall
  rw [destination (bound_calls e d),continuation_eq (bound_calls e d)]
  rfl

theorem SpaceStart.arg_align (h : SpaceStart a s) (e : Loaded l a) :
    (spaceCall a s).output.toNat % 8 = 0 := e.geometry.output_align e.stackAligned

theorem SpaceStart.outputScope (h : SpaceStart a s) (e : Loaded l a) :
    canWrite (buffers a) ((buffers a).output .linuxRV) 8 :=
  ⟨by decide,h.arg_align e,Or.inr e.geometry.output_area⟩

theorem SpaceStart.writeGrant (h : SpaceStart a s) (e : Loaded l a) :
    OrdinaryWordWrite s (spaceCall a s).output (spaceCall a s).physical := by
  have g := e.stores _ h.fixed _ _ (h.outputScope e)
  obtain ⟨status,mode,st,priv,tr⟩ := e.translation s h.fixed
  exact ⟨g.trans,g.permit,g.data,g.unmasked,⟨status,st,priv⟩,(e.live _ h.fixed).1,mode,tr⟩

theorem SpaceStart.outputSeparate (h : SpaceStart a s) (e : Loaded l a) (z : SpaceEnv a d) :
    ∀ i < 8, ¬ z.footprint ((spaceCall a s).physical + BitVec.ofNat 64 i).toNat := by
  intro i hi
  change ¬ z.footprint (a.physical ((buffers a).output .linuxRV) + BitVec.ofNat 64 i).toNat
  rw [← e.writeLinear _ _ (h.outputScope e) _ hi]
  exact z.reserve _ hi

theorem space_fetch_room {i : Nat} (member : i ∈ Space.RISCV64.offsets) :
    i % 2 = 0 ∧ i+4 ≤ 22 :=
  (by decide +kernel : ∀ j ∈ Space.RISCV64.offsets, j % 2 = 0 ∧ j+4 ≤ 22) i member

theorem space_fetch_scope (e : Loaded l a) (z : SpaceEnv a d)
    {i : Nat} (member : i ∈ Space.RISCV64.offsets) :
    let v := childEntry (buffers a) .space + BitVec.ofNat 64 i
    let scope := spaceScope (buffers a) (d.load .space)
    scope v 4 (.InstructionFetch ()) ∧ scope v 2 (.InstructionFetch ()) ∧
      scope (v + 2) 2 (.InstructionFetch ()) := by
  rw [← destination (bound_calls e d)]
  have fit := (space_fetch_room member).2
  refine ⟨.inr ⟨rfl,inside_offset z.padded fit (by decide)⟩,
    .inr ⟨rfl,inside_offset z.padded (d := i) (by change i+2 ≤ 22; omega) (by decide)⟩,
    .inr ⟨rfl,?_⟩⟩
  rw [BitVec.add_assoc,show (2 : Address) = BitVec.ofNat 64 2 by rfl,← BitVec.ofNat_add]
  exact inside_offset z.padded (by change i+2+2 ≤ 22;omega) (by decide)

end Quic.DetectLoss.Machine.RISCV64
