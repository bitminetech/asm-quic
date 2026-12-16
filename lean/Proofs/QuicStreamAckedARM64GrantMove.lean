import Proofs.QuicStreamAckedARM64LoadedImages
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

theorem Moving.services (h : Moving a b s r) (e : Loaded l a)
    (env : MoveEnv a eng)
    (i : StreamAdvance.Registered.Input (bytes s.mem) (moveArgs a eng b s)) :
    StreamAdvance.ARM64.Services (mover a eng b s i) eng.remove :=
  ⟨eng.removal b,h.removeCode e env⟩

theorem Moving.readable (h : Moving a b s r) (e : Loaded l a)
    (eng : Engines d (buffers a)) (v : Address) (n : Nat) :
    let c := moveArgs a eng b s
    inside c.stateRegion v n ∨ inside c.offsetRegion v n ∨ inside (c.stackRead os.profile) v n →
      s.mem.canRead v n = true := by
  rw [h.layout e];dsimp only
  intro region
  rw [h.writes.readable]
  apply e.readable
  rcases region with state|off|stk
  · exact Or.inl state
  · exact Or.inr (Or.inr (e.geometry.stack_read (e.geometry.move_offset (b := b) off)))
  · exact Or.inr (Or.inr (e.geometry.stack_read (e.geometry.move_read (b := b) stk)))

theorem Moving.writable (h : Moving a b s r) (e : Loaded l a)
    (eng : Engines d (buffers a)) (v : Address) (n : Nat) :
    let c := moveArgs a eng b s
    inside c.stateRegion v n ∨ inside (c.stackWrite os.profile) v n → s.mem.canWrite v n = true := by
  rw [h.layout e];dsimp only
  intro region
  rw [h.writes.writeable]
  apply e.writable
  rcases region with state|stk
  · exact Or.inl state
  · exact Or.inr (e.geometry.move_write (b := b) stk)

end Quic.StreamAcked.ARM64
