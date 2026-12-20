import Proofs.QuicRefLostARM64Safe
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}



theorem discardTraceSafe (e : Loaded l a) :
    ∀ ev ∈ discardTrace (buffers a) (spacePtr a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [discardTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 80 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl ((flags_field a).area g)
  · apply siteBound g 84 (by decide); simp
  · apply siteBound g 88 (by decide); simp

theorem earlierTraceSafe (e : Loaded l a) :
    ∀ ev ∈ earlierTrace (buffers a) (spacePtr a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [earlierTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 100 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl ((sent_field a).area g)
  · apply siteBound g 104 (by decide); simp
  · apply siteBound g 108 (by decide); simp

theorem cryptoExitSafe (e : Loaded l a) :
    ∀ ev ∈ cryptoExit (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  rcases List.mem_cons.mp hit with rfl|tail
  · apply siteBound g 116 (by decide); simp
  · exact returnTraceSafe e _ tail

theorem retireExitSafe (e : Loaded l a) :
    ∀ ev ∈ retireExit (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  rcases List.mem_cons.mp hit with rfl|tail
  · apply siteBound g 172 (by decide); simp
  · exact returnTraceSafe e _ tail

theorem streamExitSafe (e : Loaded l a) :
    ∀ ev ∈ streamExit (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  rcases List.mem_cons.mp hit with rfl|tail
  · apply siteBound g 276 (by decide); simp
  · exact returnTraceSafe e _ tail

theorem flagExitSafe (e : Loaded l a) :
    ∀ ev ∈ flagExit (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  rcases List.mem_cons.mp hit with rfl|tail
  · apply siteBound g 292 (by decide); simp
  · exact returnTraceSafe e _ tail

theorem fillTraceSafe (e : Loaded l a) :
    ∀ ev ∈ fillTrace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [fillTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 260 (by decide); simp
  · apply siteBound g 264 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 64 16 (by decide) (by decide))
  · apply siteBound g 268 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 80 8 (by decide) (by decide))

theorem liveTraceSafe (e : Loaded l a) :
    ∀ ev ∈ liveTrace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [liveTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · apply siteBound g 228 (by decide); simp
  · apply siteBound g 232 (by decide); simp

theorem connFlagTraceSafe (e : Loaded l a) :
    ∀ ev ∈ connFlagTrace (buffers a) (connection a+72), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [connFlagTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 296 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl ((a.input.field 72 (by decide) (by decide)).area g)
  · apply siteBound g 300 (by decide); simp
  · apply siteBound g 304 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl ((a.input.field 72 (by decide) (by decide)).area g)

theorem offsetTraceSafe (e : Loaded l a) :
    ∀ ev ∈ offsetTrace (buffers a) (frameRef a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [offsetTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · apply siteBound g 236 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (ref_scope e 8 8 (by decide) (by decide))
  · apply siteBound g 240 (by decide); simp

theorem paramTraceSafe (e : Loaded l a) :
    ∀ ev ∈ paramTrace (buffers a) (frameRef a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [paramTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl
  · apply siteBound g 244 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (ref_scope e 14 2 (by decide) (by decide))
  · apply siteBound g 248 (by decide); simp
  · apply siteBound g 252 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (ref_scope e 1 1 (by decide) (by decide))
  · apply siteBound g 256 (by decide); simp

theorem probe2TraceSafe (e : Loaded l a) :
    ∀ ev ∈ probe2Trace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [probe2Trace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 40 (by decide); simp
  · apply siteBound g 44 (by decide); simp
  · apply siteBound g 48 (by decide); simp

theorem probe1TraceSafe (e : Loaded l a) :
    ∀ ev ∈ probe1Trace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [probe1Trace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · apply siteBound g 52 (by decide); simp
  · apply siteBound g 56 (by decide); simp

theorem probe3TraceSafe (e : Loaded l a) :
    ∀ ev ∈ probe3Trace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [probe3Trace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 120 (by decide); simp
  · apply siteBound g 124 (by decide); simp
  · apply siteBound g 128 (by decide); simp

theorem probe5TraceSafe (e : Loaded l a) :
    ∀ ev ∈ probe5Trace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [probe5Trace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 132 (by decide); simp
  · apply siteBound g 136 (by decide); simp
  · apply siteBound g 140 (by decide); simp

theorem probe6TraceSafe (e : Loaded l a) :
    ∀ ev ∈ probe6Trace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [probe6Trace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 144 (by decide); simp
  · apply siteBound g 148 (by decide); simp
  · apply siteBound g 152 (by decide); simp

theorem probe9TraceSafe (e : Loaded l a) :
    ∀ ev ∈ probe9Trace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [probe9Trace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · apply siteBound g 156 (by decide); simp
  · apply siteBound g 160 (by decide); simp

theorem probe4TraceSafe (e : Loaded l a) :
    ∀ ev ∈ probe4Trace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [probe4Trace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 176 (by decide); simp
  · apply siteBound g 180 (by decide); simp
  · apply siteBound g 184 (by decide); simp

theorem probe7TraceSafe (e : Loaded l a) :
    ∀ ev ∈ probe7Trace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [probe7Trace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 188 (by decide); simp
  · apply siteBound g 192 (by decide); simp
  · apply siteBound g 196 (by decide); simp

theorem probe8TraceSafe (e : Loaded l a) :
    ∀ ev ∈ probe8Trace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [probe8Trace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 200 (by decide); simp
  · apply siteBound g 204 (by decide); simp
  · apply siteBound g 208 (by decide); simp

theorem resolveTraceSafe (e : Loaded l a) :
    ∀ ev ∈ resolveTrace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [resolveTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · apply siteBound g 72 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 64 8 (by decide) (by decide))))
  · apply siteBound g 76 (by decide); simp

theorem retireTraceSafe (e : Loaded l a) :
    ∀ ev ∈ retireTrace (buffers a) (frameRef a) (connection a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [retireTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · apply siteBound g 164 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (ref_scope e 8 8 (by decide) (by decide))
  · apply siteBound g 168 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl ((a.input.field 224 (by decide) (by decide)).area g)

theorem rewindTraceSafe (e : Loaded l a) :
    ∀ ev ∈ rewindTrace (buffers a) (spacePtr a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [rewindTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl
  apply siteBound g 112 (by decide)
  simp only [List.forall_mem_singleton,accessOK]
  exact Or.inl ((sent_field a).area g)

theorem selectTraceSafe (e : Loaded l a) :
    ∀ ev ∈ selectTrace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [selectTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · apply siteBound g 220 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (Or.inr (g.stack_read (frameScope g 64 8 (by decide) (by decide))))
  · apply siteBound g 224 (by decide); simp

theorem streamFlagTraceSafe (e : Loaded l a) (ok : answer a ≠ 0) :
    ∀ ev ∈ streamFlagTrace (buffers a) (livePtr a+48), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [streamFlagTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 280 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl ((streamField a ok).area g)
  · apply siteBound g 284 (by decide); simp
  · apply siteBound g 288 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl ((streamField a ok).area g)

theorem retryReadSafe (e : Loaded l a) :
    ∀ ev ∈ retryRead (buffers a) (frameRef a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [retryRead,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · apply siteBound g 92 (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (ref_scope e 8 8 (by decide) (by decide))
  · apply siteBound g 96 (by decide); simp

end Quic.RefLost.ARM64
