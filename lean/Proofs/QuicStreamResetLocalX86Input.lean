import Expected.QuicStreamResetLocalModel
import Proofs.QuicStreamResetLocalX86Invoke
import Proofs.QuicStreamResetLocalGeometry
import Expected.QuicStreamResetLocalX86Entry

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


theorem offsetValue (e : Loaded l a) (atD : AtDrop a s) :
    D.offsetWord (bytes s.mem) (childArgs a s) = origin a := by
  rw [childCoordinates e atD]
  let p := buffers a
  change readLE (bytes s.mem) p.offset.toNat 8 = readLE (initialBytes a) p.offset.toNat 8
  apply StreamDrop.readLE_agree
  intro i hi
  have fit : i+1 ≤ p.offsetRegion.size := hi
  have nat : (p.offset+BitVec.ofNat 64 i).toNat = p.offset.toNat + i :=
    offset_nat e.geometry.offsetValid fit (by decide : 0 < 1)
  rw [← nat]
  have safe := e.geometry.inputSafe (v := p.offset + BitVec.ofNat 64 i)
    (Or.inl (within e.geometry.offsetValid hi))
  change StreamDrop.X86_64.bytes s.mem (p.offset + BitVec.ofNat 64 i).toNat =
    StreamDrop.X86_64.bytes a.initial.mem (p.offset + BitVec.ofNat 64 i).toNat
  rw [bytes_address,bytes_address,atD.memory _ safe]

theorem childInput (e : Loaded l a) (atD : AtDrop a s)
    (fresh : already (original a) (origin a) = false)
    (view : ∀ i < (buffers a).extent, current a s i = updated (original a) (origin a) (errorCode a) i) :
    ∃ input : D.Input (bytes s.mem) (childArgs a s),
      D.publicKey input = dropKey os.profile (publicKey a.input) ∧
      input.offsets = a.input.tx ∧ input.receive = a.input.rx ∧
      ∀ {es : List Event} {t : Cpu}, StreamDrop.X86_64.Completed a.callee (childCall a s input) es t →
        Outcome a.input.heap (origin a) (errorCode a) a.input.tx a.input.rx (current a t) := by
  have offset := offsetValue e atD
  have arenaEq (t : Cpu) : D.stateBytes (bytes t.mem) (childArgs a s) = current a t := by
    rw [childCoordinates e atD]; rfl
  have view' : ∀ i < (buffers a).extent,
      D.stateBytes (bytes s.mem) (childArgs a s) i = updated (original a) (origin a) (errorCode a) i := by
    rw [arenaEq]; exact view
  let input := dropInput (p := childArgs a s) rfl a.input.queues a.input.exclusive view' offset
  refine ⟨input,?_,rfl,rfl,?_⟩
  · have done : StreamDrop.receiveDone (D.stateBytes (bytes s.mem) (childArgs a s)) (origin a) = true :=
      done_view a.input.slot view'
    unfold StreamDrop.Registered.publicKey
    rw [offset,done]
    change StreamDrop.Registered.Public.mk (childArgs a s) (origin a) a.input.tx a.input.rx true
      a.input.heap.start a.input.heap.top (· ∈ a.input.heap.blocks) a.input.heap.freeList = _
    simp only [dropKey, publicKey, StreamDrop.Registered.Public.mk.injEq,and_true]
    exact childCoordinates e atD
  · intro es t cert
    have outcome : StreamDrop.Outcome input.heap (D.offsetWord (bytes s.mem) (childArgs a s))
        a.input.tx a.input.rx (D.stateBytes (bytes t.mem) (childArgs a s)) := cert.result
    rw [offset,arenaEq t] at outcome
    exact firstReset a.input.queues fresh view' outcome

end Quic.StreamResetLocal.X86_64
