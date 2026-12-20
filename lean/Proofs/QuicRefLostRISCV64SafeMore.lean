import Proofs.QuicRefLostRISCV64Safe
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



theorem discardTraceSafe (e : Loaded l a) :
    ∀ ev ∈ discardTrace (buffers a) (spacePtr a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [discardTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 66 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl ((flags_field a).area g)
  · apply siteBound g 70 (by decide); simp
  · apply siteBound g 74 (by decide); simp

theorem earlierTraceSafe (e : Loaded l a) :
    ∀ ev ∈ earlierTrace (buffers a) (spacePtr a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [earlierTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · apply siteBound g 88 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl ((sent_field a).area g)
  · apply siteBound g 92 (by decide); simp

theorem cryptoExitSafe (e : Loaded l a) :
    ∀ ev ∈ cryptoExit (buffers a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  rcases List.mem_cons.mp hit with rfl|tail
  · apply siteBound g 100 (by decide); simp
  · exact returnTraceSafe e _ tail

theorem retireExitSafe (e : Loaded l a) :
    ∀ ev ∈ retireExit (buffers a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  rcases List.mem_cons.mp hit with rfl|tail
  · apply siteBound g 146 (by decide); simp
  · exact returnTraceSafe e _ tail

theorem streamExitSafe (e : Loaded l a) :
    ∀ ev ∈ streamExit (buffers a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  rcases List.mem_cons.mp hit with rfl|tail
  · apply siteBound g 222 (by decide); simp
  · exact returnTraceSafe e _ tail

theorem flagExitSafe (e : Loaded l a) :
    ∀ ev ∈ flagExit (buffers a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  rcases List.mem_cons.mp hit with rfl|tail
  · apply siteBound g 232 (by decide); simp
  · exact returnTraceSafe e _ tail

theorem fillTraceSafe (e : Loaded l a) :
    ∀ ev ∈ fillTrace (buffers a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [fillTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 210 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 80 8 (by decide) (by decide))
  · apply siteBound g 212 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 88 8 (by decide) (by decide))
  · apply siteBound g 214 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 96 8 (by decide) (by decide))

theorem liveTraceSafe (e : Loaded l a) :
    ∀ ev ∈ liveTrace (buffers a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [liveTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · apply siteBound g 186 (by decide); simp
  · apply siteBound g 188 (by decide); simp

theorem connFlagTraceSafe (e : Loaded l a) :
    ∀ ev ∈ connFlagTrace (buffers a) (connection a+72), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [connFlagTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 234 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl ((a.input.field 72 (by decide) (by decide)).area g)
  · apply siteBound g 238 (by decide); simp
  · apply siteBound g 242 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl ((a.input.field 72 (by decide) (by decide)).area g)

theorem offsetTraceSafe (e : Loaded l a) :
    ∀ ev ∈ offsetTrace (buffers a) (frameRef a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [offsetTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 192 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (ref_scope e 8 8 (by decide) (by decide))
  · apply siteBound g 194 (by decide); simp
  · apply siteBound g 196 (by decide); simp

theorem paramTraceSafe (e : Loaded l a) :
    ∀ ev ∈ paramTrace (buffers a) (frameRef a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [paramTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl
  · apply siteBound g 198 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (ref_scope e 14 2 (by decide) (by decide))
  · apply siteBound g 202 (by decide); simp
  · apply siteBound g 204 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (ref_scope e 1 1 (by decide) (by decide))
  · apply siteBound g 208 (by decide); simp

theorem probe2TraceSafe (e : Loaded l a) :
    ∀ ev ∈ probe2Trace (buffers a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [probe2Trace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 38 (by decide); simp
  · apply siteBound g 40 (by decide); simp
  · apply siteBound g 42 (by decide); simp

theorem probe1TraceSafe (e : Loaded l a) :
    ∀ ev ∈ probe1Trace (buffers a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [probe1Trace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · apply siteBound g 46 (by decide); simp
  · apply siteBound g 48 (by decide); simp

theorem probe3TraceSafe (e : Loaded l a) :
    ∀ ev ∈ probe3Trace (buffers a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [probe3Trace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 102 (by decide); simp
  · apply siteBound g 106 (by decide); simp
  · apply siteBound g 108 (by decide); simp

theorem probe5TraceSafe (e : Loaded l a) :
    ∀ ev ∈ probe5Trace (buffers a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [probe5Trace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 112 (by decide); simp
  · apply siteBound g 116 (by decide); simp
  · apply siteBound g 118 (by decide); simp

theorem probe6TraceSafe (e : Loaded l a) :
    ∀ ev ∈ probe6Trace (buffers a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [probe6Trace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 122 (by decide); simp
  · apply siteBound g 126 (by decide); simp
  · apply siteBound g 128 (by decide); simp

theorem probe9TraceSafe (e : Loaded l a) :
    ∀ ev ∈ probe9Trace (buffers a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [probe9Trace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · apply siteBound g 132 (by decide); simp
  · apply siteBound g 134 (by decide); simp

theorem probe4TraceSafe (e : Loaded l a) :
    ∀ ev ∈ probe4Trace (buffers a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [probe4Trace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 148 (by decide); simp
  · apply siteBound g 150 (by decide); simp
  · apply siteBound g 152 (by decide); simp

theorem probe7TraceSafe (e : Loaded l a) :
    ∀ ev ∈ probe7Trace (buffers a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [probe7Trace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 156 (by decide); simp
  · apply siteBound g 160 (by decide); simp
  · apply siteBound g 162 (by decide); simp

theorem probe8TraceSafe (e : Loaded l a) :
    ∀ ev ∈ probe8Trace (buffers a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [probe8Trace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 166 (by decide); simp
  · apply siteBound g 170 (by decide); simp
  · apply siteBound g 172 (by decide); simp

theorem resolveTraceSafe (e : Loaded l a) :
    ∀ ev ∈ resolveTrace (buffers a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [resolveTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · apply siteBound g 62 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 80 8 (by decide) (by decide))))
  · apply siteBound g 64 (by decide); simp

theorem retireTraceSafe (e : Loaded l a) :
    ∀ ev ∈ retireTrace (buffers a) (frameRef a) (connection a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [retireTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · apply siteBound g 138 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (ref_scope e 8 8 (by decide) (by decide))
  · apply siteBound g 142 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl ((a.input.field 224 (by decide) (by decide)).area g)

theorem rewindTraceSafe (e : Loaded l a) :
    ∀ ev ∈ rewindTrace (buffers a) (spacePtr a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [rewindTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl
  apply siteBound g 96 (by decide)
  simp only [List.forall_mem_singleton,accessOK]
  exact Or.inl ((sent_field a).area g)

theorem selectTraceSafe (e : Loaded l a) :
    ∀ ev ∈ selectTrace (buffers a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [selectTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · apply siteBound g 182 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 80 8 (by decide) (by decide))))
  · apply siteBound g 184 (by decide); simp

theorem streamFlagTraceSafe (e : Loaded l a) (ok : answer a ≠ 0) :
    ∀ ev ∈ streamFlagTrace (buffers a) (livePtr a+48), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [streamFlagTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 224 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl ((streamField a ok).area g)
  · apply siteBound g 226 (by decide); simp
  · apply siteBound g 230 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl ((streamField a ok).area g)

theorem retryReadSafe (e : Loaded l a) :
    ∀ ev ∈ retryRead (buffers a) (frameRef a), allowed .linuxRV (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [retryRead,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 78 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (ref_scope e 8 8 (by decide) (by decide))
  · apply siteBound g 82 (by decide); simp
  · apply siteBound g 84 (by decide); simp

end Quic.RefLost.RISCV64
