import Proofs.QuicRefAckedRISCV64Stream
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




theorem streamSafe (e : Loaded l a) :
    ∀ ev ∈ streamTrace (buffers a) (frameRef a), allowed .linuxRV (buffers a) ev := by
  have g := e.geometry
  intro ev hit
  unfold streamTrace at hit
  simp only [List.mem_append,List.mem_singleton] at hit
  rcases hit with ((((sel|live)|off)|fields)|stores)|(setup|rfl)
  · exact selectSafe g _ sel
  · exact liveSafe e _ live
  · simp only [offsetTrace,List.mem_cons,List.not_mem_nil,or_false] at off
    rcases off with rfl|rfl|rfl
    · apply siteBound g 64 (by decide)
      simp only [List.forall_mem_singleton,accessOK]
      exact Or.inl (ref_scope e 8 8 (by decide) (by decide))
    · apply siteBound g 66 (by decide)
      simp
    · apply siteBound g 68 (by decide)
      simp
  · simp only [paramTrace,List.mem_cons,List.not_mem_nil,or_false] at fields
    rcases fields with rfl|rfl|rfl
    · apply siteBound g 70 (by decide)
      simp only [List.forall_mem_singleton,accessOK]
      exact Or.inl (ref_scope e 14 2 (by decide) (by decide))
    · apply siteBound g 74 (by decide)
      simp only [List.forall_mem_singleton,accessOK]
      exact Or.inl (ref_scope e 1 1 (by decide) (by decide))
    · apply siteBound g 78 (by decide)
      simp
  · simp only [fillTrace,List.mem_cons,List.not_mem_nil,or_false] at stores
    rcases stores with rfl|rfl|rfl
    · apply siteBound g 80 (by decide)
      simp only [List.forall_mem_singleton,accessOK]
      exact Or.inr (frameScope g 88 8 (by decide) (by decide))
    · apply siteBound g 82 (by decide)
      simp only [List.forall_mem_singleton,accessOK]
      exact Or.inr (frameScope g 96 8 (by decide) (by decide))
    · apply siteBound g 84 (by decide)
      simp only [List.forall_mem_singleton,accessOK]
      exact Or.inr (frameScope g 104 8 (by decide) (by decide))
  · simp only [streamSetup,List.mem_cons,List.not_mem_nil,or_false] at setup
    rcases setup with rfl|rfl
    · apply siteBound g 86 (by decide)
      simp
    · apply siteBound g 88 (by decide)
      simp
  · exact callSafe g .stream

theorem backSafe (g : Geometry .linuxRV p) :
    ∀ ev ∈ backTrace p, allowed .linuxRV p ev := by
  intro ev hit
  obtain rfl := List.mem_singleton.mp hit
  apply siteBound g 94 (by decide)
  simp

end Quic.RefAcked.RISCV64
