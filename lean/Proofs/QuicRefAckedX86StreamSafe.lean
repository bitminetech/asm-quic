import Proofs.QuicRefAckedX86Stream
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


theorem streamSafe (e : Loaded l a) :
    ∀ ev ∈ streamTrace (buffers a) (frameRef a), allowed os.profile (buffers a) ev := by
  have g := e.geometry
  intro ev hit
  unfold streamTrace at hit
  simp only [List.mem_append,List.mem_singleton] at hit
  rcases hit with ((((sel|live)|off)|fields)|stores)|(setup|rfl)
  · exact selectSafe g _ sel
  · exact liveSafe e _ live
  · simp only [offsetTrace,List.mem_cons,List.not_mem_nil,or_false] at off
    rcases off with rfl|rfl|rfl
    · apply siteBound g 52 4 (by decide) (by decide)
      simp only [List.forall_mem_singleton,accessOK]
      exact Or.inl (ref_scope e 8 8 (by decide) (by decide))
    · apply siteBound g 56 4 (by decide) (by decide)
      simp
    · apply siteBound g 60 4 (by decide) (by decide)
      simp
  · simp only [paramTrace,List.mem_cons,List.not_mem_nil,or_false] at fields
    rcases fields with rfl|rfl|rfl
    · apply siteBound g 64 4 (by decide) (by decide)
      simp only [List.forall_mem_singleton,accessOK]
      exact Or.inl (ref_scope e 14 2 (by decide) (by decide))
    · apply siteBound g 68 4 (by decide) (by decide)
      simp only [List.forall_mem_singleton,accessOK]
      exact Or.inl (ref_scope e 1 1 (by decide) (by decide))
    · apply siteBound g 72 3 (by decide) (by decide)
      simp
  · simp only [fillTrace,List.mem_cons,List.not_mem_nil,or_false] at stores
    rcases stores with rfl|rfl|rfl
    · apply siteBound g 75 5 (by decide) (by decide)
      simp only [List.forall_mem_singleton,accessOK]
      exact Or.inr (frameScope g 8 8 (by decide) (by decide))
    · apply siteBound g 80 5 (by decide) (by decide)
      simp only [List.forall_mem_singleton,accessOK]
      exact Or.inr (frameScope g 16 8 (by decide) (by decide))
    · apply siteBound g 85 5 (by decide) (by decide)
      simp only [List.forall_mem_singleton,accessOK]
      exact Or.inr (frameScope g 24 8 (by decide) (by decide))
  · simp only [streamSetup,List.mem_cons,List.not_mem_nil,or_false] at setup
    rcases setup with rfl|rfl
    · apply siteBound g 90 3 (by decide) (by decide)
      simp
    · apply siteBound g 93 3 (by decide) (by decide)
      simp
  · exact callSafe g .stream

theorem backSafe (g : Geometry os.profile p) :
    ∀ ev ∈ backTrace p, allowed os.profile p ev := by
  intro ev hit
  obtain rfl := List.mem_singleton.mp hit
  apply siteBound g 101 2 (by decide) (by decide)
  simp

end Quic.RefAcked.X86_64
