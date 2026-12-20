import Proofs.QuicRefLostX86Safe
import Proofs.QuicRefLostGeometry

namespace Quic.RefLost.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefLost.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)

theorem discardTraceSafe (e : Loaded l a) :
    ∀ ev ∈ discardTrace (buffers a) (spacePtr a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [discardTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · apply siteBound g 66 7 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl ((flags_field a).area g)
  · apply siteBound g 73 6 (by decide) (by decide); simp

theorem earlierTraceSafe (e : Loaded l a) :
    ∀ ev ∈ earlierTrace (buffers a) (spacePtr a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [earlierTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · apply siteBound g 91 7 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl ((sent_field a).area g)
  · apply siteBound g 98 6 (by decide) (by decide); simp

theorem cryptoExitSafe (e : Loaded l a) :
    ∀ ev ∈ cryptoExit (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  rcases List.mem_cons.mp hit with rfl|tail
  · apply siteBound g 111 5 (by decide) (by decide); simp
  · exact returnTraceSafe e _ tail

theorem retireExitSafe (e : Loaded l a) :
    ∀ ev ∈ retireExit (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  rcases List.mem_cons.mp hit with rfl|tail
  · apply siteBound g 166 2 (by decide) (by decide); simp
  · exact returnTraceSafe e _ tail

theorem streamExitSafe (e : Loaded l a) :
    ∀ ev ∈ streamExit (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  rcases List.mem_cons.mp hit with rfl|tail
  · apply siteBound g 269 2 (by decide) (by decide); simp
  · exact returnTraceSafe e _ tail

theorem flagExitSafe (e : Loaded l a) :
    ∀ ev ∈ flagExit (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  rcases List.mem_cons.mp hit with rfl|tail
  · apply siteBound g 275 2 (by decide) (by decide); simp
  · exact returnTraceSafe e _ tail

theorem fillTraceSafe (e : Loaded l a) :
    ∀ ev ∈ fillTrace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [fillTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl
  · apply siteBound g 250 3 (by decide) (by decide); simp
  · apply siteBound g 253 3 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact by rw [show frame p = slot p 0 from (BitVec.add_zero _).symm];exact Or.inr (frameScope g 0 8 (by decide) (by decide))
  · apply siteBound g 256 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 8 8 (by decide) (by decide))
  · apply siteBound g 260 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inr (frameScope g 16 8 (by decide) (by decide))

theorem liveTraceSafe (e : Loaded l a) :
    ∀ ev ∈ liveTrace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [liveTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 215 4 (by decide) (by decide); simp
  · apply siteBound g 219 3 (by decide) (by decide); simp
  · apply siteBound g 222 2 (by decide) (by decide); simp

theorem connFlagTraceSafe (e : Loaded l a) :
    ∀ ev ∈ connFlagTrace (buffers a) (connection a+72), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [connFlagTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl
  apply siteBound g 277 5 (by decide) (by decide)
  simp only [List.forall_mem_cons,accessOK]
  exact ⟨Or.inl ((a.input.field 72 (by decide) (by decide)).area g),Or.inl ((a.input.field 72 (by decide) (by decide)).area g),by simp⟩

theorem offsetTraceSafe (e : Loaded l a) :
    ∀ ev ∈ offsetTrace (buffers a) (frameRef a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [offsetTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 224 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (ref_scope e 8 8 (by decide) (by decide))
  · apply siteBound g 228 4 (by decide) (by decide); simp
  · apply siteBound g 232 4 (by decide) (by decide); simp

theorem paramTraceSafe (e : Loaded l a) :
    ∀ ev ∈ paramTrace (buffers a) (frameRef a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [paramTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl|rfl
  · apply siteBound g 236 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (ref_scope e 14 2 (by decide) (by decide))
  · apply siteBound g 240 3 (by decide) (by decide); simp
  · apply siteBound g 243 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (ref_scope e 1 1 (by decide) (by decide))
  · apply siteBound g 247 3 (by decide) (by decide); simp

theorem probe2TraceSafe (e : Loaded l a) :
    ∀ ev ∈ probe2Trace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [probe2Trace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 30 3 (by decide) (by decide); simp
  · apply siteBound g 33 3 (by decide) (by decide); simp
  · apply siteBound g 36 6 (by decide) (by decide); simp

theorem probe1TraceSafe (e : Loaded l a) :
    ∀ ev ∈ probe1Trace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [probe1Trace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · apply siteBound g 42 3 (by decide) (by decide); simp
  · apply siteBound g 45 2 (by decide) (by decide); simp

theorem probe3TraceSafe (e : Loaded l a) :
    ∀ ev ∈ probe3Trace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [probe3Trace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 116 5 (by decide) (by decide); simp
  · apply siteBound g 121 2 (by decide) (by decide); simp
  · apply siteBound g 123 6 (by decide) (by decide); simp

theorem probe5TraceSafe (e : Loaded l a) :
    ∀ ev ∈ probe5Trace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [probe5Trace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 129 5 (by decide) (by decide); simp
  · apply siteBound g 134 2 (by decide) (by decide); simp
  · apply siteBound g 136 6 (by decide) (by decide); simp

theorem probe6TraceSafe (e : Loaded l a) :
    ∀ ev ∈ probe6Trace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [probe6Trace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 142 4 (by decide) (by decide); simp
  · apply siteBound g 146 2 (by decide) (by decide); simp
  · apply siteBound g 148 2 (by decide) (by decide); simp

theorem probe9TraceSafe (e : Loaded l a) :
    ∀ ev ∈ probe9Trace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [probe9Trace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · apply siteBound g 150 2 (by decide) (by decide); simp
  · apply siteBound g 152 2 (by decide) (by decide); simp

theorem probe4TraceSafe (e : Loaded l a) :
    ∀ ev ∈ probe4Trace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [probe4Trace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 168 6 (by decide) (by decide); simp
  · apply siteBound g 174 2 (by decide) (by decide); simp
  · apply siteBound g 176 2 (by decide) (by decide); simp

theorem probe7TraceSafe (e : Loaded l a) :
    ∀ ev ∈ probe7Trace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [probe7Trace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 178 6 (by decide) (by decide); simp
  · apply siteBound g 184 2 (by decide) (by decide); simp
  · apply siteBound g 186 2 (by decide) (by decide); simp

theorem probe8TraceSafe (e : Loaded l a) :
    ∀ ev ∈ probe8Trace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [probe8Trace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 188 6 (by decide) (by decide); simp
  · apply siteBound g 194 2 (by decide) (by decide); simp
  · apply siteBound g 196 2 (by decide) (by decide); simp

theorem resolveTraceSafe (e : Loaded l a) :
    ∀ ev ∈ resolveTrace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [resolveTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · apply siteBound g 59 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact by rw [show frame p = slot p 0 from (BitVec.add_zero _).symm];exact Or.inr (Or.inr (g.stack_read (frameScope g 0 8 (by decide) (by decide))))
  · apply siteBound g 63 3 (by decide) (by decide); simp

theorem retireTraceSafe (e : Loaded l a) :
    ∀ ev ∈ retireTrace (buffers a) (frameRef a) (connection a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [retireTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl
  · apply siteBound g 154 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (ref_scope e 8 8 (by decide) (by decide))
  · apply siteBound g 158 8 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl ((a.input.field 224 (by decide) (by decide)).area g)

theorem rewindTraceSafe (e : Loaded l a) :
    ∀ ev ∈ rewindTrace (buffers a) (spacePtr a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [rewindTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl
  apply siteBound g 104 7 (by decide) (by decide)
  simp only [List.forall_mem_singleton,accessOK]
  exact Or.inl ((sent_field a).area g)

theorem selectTraceSafe (e : Loaded l a) :
    ∀ ev ∈ selectTrace (buffers a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [selectTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 206 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact by rw [show frame p = slot p 0 from (BitVec.add_zero _).symm];exact Or.inr (Or.inr (g.stack_read (frameScope g 0 8 (by decide) (by decide))))
  · apply siteBound g 210 3 (by decide) (by decide); simp
  · apply siteBound g 213 2 (by decide) (by decide); simp

theorem streamFlagTraceSafe (e : Loaded l a) (ok : answer a ≠ 0) :
    ∀ ev ∈ streamFlagTrace (buffers a) (livePtr a+48), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [streamFlagTrace,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl
  apply siteBound g 271 4 (by decide) (by decide)
  simp only [List.forall_mem_cons,accessOK]
  exact ⟨Or.inl ((streamField a ok).area g),Or.inl ((streamField a ok).area g),by simp⟩

theorem retryReadSafe (e : Loaded l a) :
    ∀ ev ∈ retryRead (buffers a) (frameRef a), allowed os.profile (buffers a) ev := by
  let p := buffers a
  have g := e.geometry
  intro ev hit
  simp only [retryRead,List.mem_cons,List.not_mem_nil,or_false] at hit
  rcases hit with rfl|rfl|rfl
  · apply siteBound g 79 4 (by decide) (by decide)
    simp only [List.forall_mem_singleton,accessOK]
    exact Or.inl (ref_scope e 8 8 (by decide) (by decide))
  · apply siteBound g 83 4 (by decide) (by decide); simp
  · apply siteBound g 87 4 (by decide) (by decide); simp

end Quic.RefLost.X86_64
