import Proofs.QuicRefAckedRISCV64Cert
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

open Quic.RISCV64.WordRAM

theorem FindStart.outputScope (h : FindStart a s) (e : Loaded l a) :
    canWrite (buffers a) ((buffers a).arg .linuxRV) 8 :=
  ⟨by decide,h.arg_align e,Or.inr e.geometry.output_area⟩

theorem FindStart.writeGrant (h : FindStart a s) (e : Loaded l a) :
    OrdinaryWordWrite s (findCall a s).output (findCall a s).physical := by
  have g := e.stores _ h.fixed _ _ (h.outputScope e)
  obtain ⟨status,mode,st,priv,tr⟩ := e.translation s h.fixed
  exact ⟨g.trans,g.permit,g.data,g.unmasked,⟨status,st,priv⟩,(e.live _ h.fixed).1,mode,tr⟩

theorem FindStart.outputSeparate (h : FindStart a s) (e : Loaded l a) (z : FindEnv a d) :
    ∀ i < 8, ¬ z.footprint ((findCall a s).physical + BitVec.ofNat 64 i).toNat := by
  intro i hi
  change ¬ z.footprint (a.physical ((buffers a).arg .linuxRV) + BitVec.ofNat 64 i).toNat
  rw [← e.writeLinear _ _ (h.outputScope e) _ hi]
  exact z.reserve _ hi

theorem fetch_room {i : Nat} (member : i ∈ RefStream.RISCV64.offsets) :
    i % 2 = 0 ∧ i+4 ≤ 66 :=
  (by decide +kernel : ∀ j ∈ RefStream.RISCV64.offsets, j % 2 = 0 ∧ j+4 ≤ 66) i member

theorem fetch_scope (e : Loaded l a) (z : FindEnv a d)
    {i : Nat} (member : i ∈ RefStream.RISCV64.offsets) :
    let v := childEntry (buffers a) .find + BitVec.ofNat 64 i
    let scope := findScope (buffers a) (d.load .find)
    scope v 4 (.InstructionFetch ()) ∧ scope v 2 (.InstructionFetch ()) ∧
      scope (v + 2) 2 (.InstructionFetch ()) := by
  rw [← destination (bound_calls e d)]
  have fit := (fetch_room member).2
  refine ⟨.inr ⟨rfl,inside_offset z.valid fit (by decide)⟩,
    .inr ⟨rfl,inside_offset z.valid (d := i) (by change i+2 ≤ 66; omega) (by decide)⟩,
    .inr ⟨rfl,?_⟩⟩
  rw [BitVec.add_assoc,show (2 : Address) = BitVec.ofNat 64 2 by rfl,← BitVec.ofNat_add]
  exact inside_offset z.valid (by change i+2+2 ≤ 66;omega) (by decide)

end Quic.RefAcked.RISCV64
