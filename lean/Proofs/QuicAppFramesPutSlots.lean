import Proofs.QuicAppFramesPutArea
import Proofs.QuicAppFramesGuard
import Proofs.QuicAppFramesWire
import Proofs.QuicAppFramesGateInput

namespace Quic.AppFrames.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.StreamFree.Registered (subvalid wordAt)
open Quic.StreamFrame.Registered (Placed)

variable {p : Profile} {b : Buffers} {j : Field} {m t u : Bytes}
    {slots : List (Nat × Address)}

def Field.control : Field → Control
  | .retire => .retire
  | .data => .data
  | .streams => .streams

def Field.ptr (j : Field) (b : Buffers) := b.connection + BitVec.ofNat 64 j.source

theorem Field.range (j : Field) (g : Geometry p b) :
    inside b.state (j.ptr b) 8 := g.connectionRead (by cases j <;> decide)

theorem Field.aligned (j : Field) (g : Geometry p b) :
    (j.ptr b).toNat % 8 = 0 := by
  exact g.connectionAligned (d := j.source) (by cases j <;> decide) (by cases j <;> decide)

def ControlData (b : Buffers) (m : Bytes) :=
  ∀ j : Field, j ≠ .retire → wordAt m (j.ptr b) = (j.number b.q).toBitVec

theorem ControlData.start (g : Geometry p b) {word : Word} (fields : Inputs b word)
    (original : Views word m) : ControlData b m := by
  intro j h
  rw [← original (j.ptr b) (subvalid g.state (j.range g))]
  cases j
  · contradiction
  · exact fields.rx
  · exact fields.peer

theorem ControlData.preserve (data : ControlData b m) (g : Geometry p b)
    (same : ∀ v : Address, b.state.Contains v → t v.toNat = m v.toNat) : ControlData b t :=
  fun j h => (sameWord g.state (j.range g) same).trans (data j h)

theorem Installed.field (bank : Installed p b m t slots) (g : Geometry p b)
    (data : ControlData b m) (j : Field)
    (retire : j = .retire → wordAt m (b.connection+224) = b.q.sequence.toBitVec) :
    wordAt t (j.ptr b) = (j.number b.q).toBitVec := by
  by_cases h : j = .retire
  · subst j
    exact (sameWord g.state (Field.range .retire g) (fun _ => bank.state g)).trans (retire rfl)
  · exact data.preserve g (fun _ => bank.state g) j h

def putSlots (p : Profile) (b : Buffers) (j : Field) (slots : List (Nat × Address)) :=
  (bodyStart p,(j.number b.q).toBitVec)::slots

theorem Installed.stageField (bank : Installed p b m t slots) (g : Geometry p b)
    (fresh : ∀ d ∈ slots.map Prod.fst, bodyStart p + 8 ≤ d ∨ d+8 ≤ bodyStart p)
    (store : u = Quic.StreamFree.Registered.written t (Field.input p b) (j.number b.q).toBitVec) :
    Installed p b m u (putSlots p b j slots) :=
  bank.push (i := bodyStart p) g (by cases p <;> decide) (by cases p <;> decide)
    fresh store

theorem Installed.stagedValue (bank : Installed p b m t (putSlots p b j slots)) :
    wordAt t (Field.input p b) = (j.number b.q).toBitVec := bank.value _ _ (.head _)

theorem Installed.stagedCap (bank : Installed p b m t (putSlots p b j slots))
    (hit : (bodyStart p+8,(8 : Address)) ∈ slots) :
    wordAt t (Field.cap p b) = 8 := bank.value _ _ (List.mem_cons_of_mem _ hit)

end Quic.AppFrames.Registered
