import Proofs.QuicStreamResetLocalX86Steps
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalX86Entry
import Proofs.QuicStreamDropX86

namespace Quic.StreamResetLocal.X86_64

open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamResetLocal.Registered

open Quic.HeapAlloc (Heap Write readLE)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.Registered (inside)
open Quic.HeapFree.X86_64 (ambient preserved)

set_option maxHeartbeats 2400000
set_option maxRecDepth 18000
set_option linter.unusedSimpArgs false

variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : Cpu} {p : Buffers}

export Quic.StreamDrop.X86_64 (MemoryFrame bytes_address address_inside)
theorem code_size (os : OS) (p : Buffers) : (p.code os.profile).size = 69 := by
  cases os <;> rfl

theorem currentImage {m : Mem} (entry : Loaded l a)
    (f : MemoryFrame (allowed (buffers a)) a.initial.mem m) :
    readsImage m.read (buffers a).entry x86Image := by
  have out (i : Nat) (hi : i < 69) :
      ¬ allowed (buffers a) ((buffers a).entry + BitVec.ofNat 64 i) := by
    apply entry.geometry.codeSafe
    exact address_inside _ entry.geometry.codeValid (by
      change i < ((buffers a).code os.profile).size
      rwa [code_size])
  have img := entry.wrapperImage
  rw [← entry.link.parent] at img
  exact f.image img out

theorem keepInput {m : Mem} (e : Loaded l a)
    (f : MemoryFrame (allowed (buffers a)) a.initial.mem m) (v : Address)
    (hit : v = (buffers a).offset ∨ v = (buffers a).error) :
    m.readSize .q v = a.initial.mem.readSize .q v := by
  apply f.read64
  intro i hi
  apply e.geometry.inputSafe
  rcases hit with rfl|rfl
  · exact Or.inl (address_inside _ e.geometry.offsetValid hi)
  · exact Or.inr (address_inside _ e.geometry.errorValid hi)

theorem arenaRead (m : Mem) (g : Geometry os.profile p) {d : Nat} (fit : d+8 ≤ p.extent) :
    (m.readSize .q (p.state + BitVec.ofNat 64 d)).toNat = readLE (arena (bytes m) p) d 8 :=
  StreamDrop.X86_64.read_arena m (p := p.drop os.profile) g.stateValid fit

theorem arenaStore (m : Mem) (g : Geometry os.profile p) {d : Nat}
    (fit : d+8 ≤ p.extent) (v : Address) :
    arena (bytes (m.writeSize .q (p.state + BitVec.ofNat 64 d) v)) p =
      (Write.mk d 8 v.toNat).apply (arena (bytes m) p) := by
  simpa only [BitVec.ofNat_toNat] using
    StreamDrop.X86_64.arena_store (p.drop os.profile) m g.stateValid fit v.toNat

end Quic.StreamResetLocal.X86_64
