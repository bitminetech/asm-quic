import Proofs.QuicStreamResetLocalARM64Steps
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalARM64Entry
import Proofs.QuicStreamDropARM64

namespace Quic.StreamResetLocal.ARM64

open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State} {p : Buffers}

export Quic.StreamDrop.ARM64 (MemoryFrame bytes_address address_inside spAligned_of_mod)
theorem code_size (os : OS) (p : Buffers) : (p.code os.profile).size = 84 := by
  cases os <;> rfl

theorem currentImage {m : Memory} (entry : Loaded l a)
    (f : MemoryFrame (allowed (buffers a)) a.initial.mem m) :
    HasImage (buffers a).entry m := by
  have out (i : Nat) (hi : i < 84) :
      ¬ allowed (buffers a) ((buffers a).entry + BitVec.ofNat 64 i) := by
    apply entry.geometry.codeSafe
    exact address_inside _ entry.geometry.codeValid (by
      change i < ((buffers a).code os.profile).size
      rwa [code_size])
  have img := entry.wrapperImage
  rw [← entry.link.parent] at img
  intro i
  obtain ⟨aligned, executable, fetched⟩ := img i
  refine ⟨aligned, (f.executable _ _).trans executable, ?_⟩
  rw [← fetched, f.read32]
  intro j fit
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply out
  have bound : i.val < 21 := i.isLt
  omega

theorem keepInput {m : Memory} (e : Loaded l a)
    (f : MemoryFrame (allowed (buffers a)) a.initial.mem m) (v : Address)
    (hit : v = (buffers a).offset ∨ v = (buffers a).error) :
    m.read64 v = a.initial.mem.read64 v := by
  apply f.read64
  intro i hi
  apply e.geometry.inputSafe
  rcases hit with rfl|rfl
  · exact Or.inl (address_inside _ e.geometry.offsetValid hi)
  · exact Or.inr (address_inside _ e.geometry.errorValid hi)

theorem arenaRead (m : Memory) (g : Geometry os.profile p) {d : Nat} (fit : d+8 ≤ p.extent) :
    (m.read64 (p.state + BitVec.ofNat 64 d)).toNat = readLE (arena (bytes m) p) d 8 :=
  StreamDrop.ARM64.read_arena m (p := p.drop os.profile) g.stateValid fit

theorem arenaStore (m : Memory) (g : Geometry os.profile p) {d : Nat}
    (fit : d+8 ≤ p.extent) (v : Address) :
    arena (bytes (m.write64 (p.state + BitVec.ofNat 64 d) v)) p =
      (Write.mk d 8 v.toNat).apply (arena (bytes m) p) := by
  simpa only [BitVec.ofNat_toNat] using
    StreamDrop.ARM64.arena_store (p.drop os.profile) m g.stateValid fit v.isLt

end Quic.StreamResetLocal.ARM64
