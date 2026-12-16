import Proofs.QuicStreamAckedMoveImages
import Proofs.QuicStreamAckedARM64Borrow
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {b : Bool} {eng : Engines d (buffers a)}

theorem Moving.bodyCode (h : Moving a b s r) (e : Loaded l a) (env : MoveEnv a eng) :
    StreamAdvance.ARM64.HasImage (d.load (moveSite b)).actualEntry s.mem := by
  have code := (eng.body (bound_calls e d) b)
  intro i
  obtain ⟨aligned,executable,fetched⟩ := env.body b i
  refine ⟨aligned,(h.writes.executable _ _).trans executable,?_⟩
  rw [← fetched,h.writes.read32]
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have size : (StreamAdvance.Registered.fetchImage os.profile).length = 4 * StreamAdvance.ARM64.words.length := by
    cases os <;> decide +kernel
  apply text_at code
  change _ < (StreamAdvance.Registered.fetchImage os.profile).length
  rw [size]
  have := i.isLt
  omega

theorem Moving.heapCode (h : Moving a b s r) (e : Loaded l a) (env : MoveEnv a eng) :
    HeapFree.ARM64.HasImage eng.heap.actualEntry s.mem := by
  have code := (eng.heapImage (bound_calls e d))
  intro i
  obtain ⟨aligned,executable,fetched⟩ := env.heap i
  refine ⟨aligned,(h.writes.executable _ _).trans executable,?_⟩
  rw [← fetched,h.writes.read32]
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have size : StreamAdvance.Registered.heapText os.profile = 4 * HeapFree.ARM64.words.length := by
    cases os <;> decide +kernel
  apply text_at code
  change _ < StreamAdvance.Registered.heapText os.profile
  rw [size]
  have := i.isLt
  omega

theorem Moving.removeCode (h : Moving a b s r) (e : Loaded l a) (env : MoveEnv a eng) :
    RangesRemove.ARM64.HasImage eng.remove.actualEntry s.mem := by
  have code := (eng.removeImage (bound_calls e d))
  intro i
  obtain ⟨aligned,executable,fetched⟩ := env.remove i
  refine ⟨aligned,(h.writes.executable _ _).trans executable,?_⟩
  rw [← fetched,h.writes.read32]
  intro j hj
  rw [BitVec.add_assoc,← BitVec.ofNat_add]
  have size : StreamAdvance.Registered.removeText os.profile = 4 * RangesRemove.ARM64.words.length := by
    cases os <;> decide +kernel
  apply text_at code
  change _ < StreamAdvance.Registered.removeText os.profile
  rw [size]
  have := i.isLt
  omega

end Quic.StreamAcked.ARM64
