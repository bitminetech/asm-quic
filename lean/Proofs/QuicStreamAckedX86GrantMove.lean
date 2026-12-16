import Proofs.QuicStreamAckedX86LoadedImages
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.RangesAdd (plan wellFormed)
open Quic.StreamAdvance (pending frontier)
variable {d : Children l} {r : Interval} {m : Bytes} {xs : List Interval}

variable {b : Bool} {eng : Engines d (buffers a)}

theorem Moving.services (h : Moving a b s r) (e : Loaded l a)
    (env : MoveEnv a eng)
    (i : StreamAdvance.Registered.Input (bytes s.mem) (moveArgs a eng b s)) :
    StreamAdvance.X86_64.Services (mover a eng b s i) eng.remove :=
  ⟨eng.removal b,h.removeCode e env⟩

theorem Moving.readable (h : Moving a b s r) (e : Loaded l a)
    (eng : Engines d (buffers a)) (v : Address) :
    let c := moveArgs a eng b s
    c.stateRegion.Contains v ∨ c.offsetRegion.Contains v ∨ (c.stackRead os.profile).Contains v →
      a.readable v ∧ canonical v = true := by
  rw [h.layout e];dsimp only
  intro region
  apply e.readable
  rcases region with state|off|stk
  · exact Or.inl state
  · exact Or.inr (Or.inr (stack_in (e.geometry.offset_in (b := b) off)))
  · exact Or.inr (Or.inr (stack_in (e.geometry.stack_in (b := b) stk)))

theorem Moving.writable (h : Moving a b s r) (e : Loaded l a)
    (eng : Engines d (buffers a)) (v : Address) :
    let c := moveArgs a eng b s
    c.stateRegion.Contains v ∨ (c.stackWrite os.profile).Contains v →
      a.writable v ∧ canonical v = true := by
  rw [h.layout e];dsimp only
  intro region
  apply e.writable
  rcases region with state|stk
  · exact Or.inl state
  · exact Or.inr (e.geometry.local_in (b := b) stk)

end Quic.StreamAcked.X86_64
