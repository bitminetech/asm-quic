import Expected.QuicStreamAckedARM64Service
import Proofs.QuicStreamAckedMoveBinding
import Proofs.QuicStreamAckedMoveResult
import Proofs.QuicStreamAckedARM64Shift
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

theorem Moving.layout (h : Moving a b s r) (e : Loaded l a) (eng : Engines d (buffers a)) :
    moveArgs a eng b s = moveLayout (buffers a) os.profile b := by
  have base := bound_calls e d
  have heap := eng.heapEntry base b
  unfold moveLayout at heap
  dsimp only at heap
  unfold moveArgs moveLayout
  rw [base.dest,heap,h.stateArg,h.offsetArg,h.link,h.sp,child_sp]
  cases os <;> rfl

theorem Moving.transfer (h : Moving a b s r) (e : Loaded l a) (eng : Engines d (buffers a))
    (v : View (buffers a) (arena a s) (phase (bytes a.initial.mem) (buffers a)).1) :
    Transfer a.input (bytes s.mem) (moveArgs a eng b s) := by
  rw [h.layout e]
  refine ⟨rfl,rfl,?_,v⟩
  change readLE (bytes s.mem) ((buffers a).offsetPtr os.profile).toNat 8 = (input a).stream
  rw [← Quic.StreamAdvance.wordNat,h.saved.word e.geometry]
  unfold key input request requestAt
  dsimp only
  rw [BitVec.ofNat_toNat,BitVec.setWidth_eq]

theorem Moving.wrapper (h : Moving a b s r) (e : Loaded l a) (env : InsertEnv a d) :
    readsImage s.mem.read8 (buffers a).entry (image os.profile) := by
  intro i hi
  have loc : ((buffers a).entry + BitVec.ofNat 64 i).toNat = (buffers a).entry.toNat+i :=
    offset_nat e.geometry.codeValid (d := i) hi (by decide : 0 < 1)
  have eq := wrapper_bytes e env h.writes i hi
  rw [← loc,bytes_address] at eq
  exact congrArg UInt8.toBitVec eq

end Quic.StreamAcked.ARM64
