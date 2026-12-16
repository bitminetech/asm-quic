import Proofs.QuicStreamAckedRISCV64Call
import Proofs.QuicStreamAckedGeometry

noncomputable section
namespace Quic.StreamAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

theorem argsSafe (g : Geometry .linuxRV p) :
    ∀ ev ∈ argsTrace p, allowed .linuxRV p ev := by
  intro ev mem
  simp only [argsTrace,List.mem_cons,List.not_mem_nil,or_false] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl
  · apply siteBound g 76 (by decide); simp
  · apply siteBound g 80 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 80 8 (by decide) (by decide))
  · apply siteBound g 82 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 88 8 (by decide) (by decide))
  · apply siteBound g 84 (by decide); simp
  · apply siteBound g 86 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 96 8 (by decide) (by decide))
  · apply siteBound g 88 (by decide); simp

theorem callSafe (g : Geometry .linuxRV p) (k : Site) :
    allowed .linuxRV p (callEvent p k) := by
  cases k
  · apply siteBound g 90 (by decide) ; simp
  · apply siteBound g 142 (by decide) ; simp
  · apply siteBound g 150 (by decide) ; simp
  · apply siteBound g 164 (by decide) ; simp
  · apply siteBound g 174 (by decide) ; simp

theorem bound_calls (e : Loaded l a) (d : Children l) : Bound d (buffers a) :=
  ⟨e.incoming.1,buffer_entry e,e.geometry.codeValid⟩

end Quic.StreamAcked.RISCV64
