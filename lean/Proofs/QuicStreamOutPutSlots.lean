import Proofs.QuicStreamOutPutArea
import Proofs.QuicStreamOutWire
import Proofs.QuicStreamOutGateInput

namespace Quic.StreamOut.Registered

open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (offset_nat)
open Quic.StreamFree.Registered (subvalid wordAt)
open Quic.StreamFrame.Registered (Placed)

variable {p : Profile} {b : Buffers} {j : Field} {m t u : Bytes}
    {slots : List (Nat × Address)}

def Field.ptr (j : Field) (b : Buffers) := b.stream + BitVec.ofNat 64 j.source

theorem Field.range (j : Field) (g : Geometry p b) :
    inside b.state (j.ptr b) 8 := g.streamRead (by cases j <;> decide)

theorem Field.aligned (j : Field) (g : Geometry p b) :
    (j.ptr b).toNat % 8 = 0 := by
  have eq : (j.ptr b).toNat = b.stream.toNat + j.source :=
    offset_nat g.slot (d := j.source) (w := 8)
      (by change _ ≤ 352;cases j <;> decide) (by decide)
  rw [eq,Nat.add_mod,g.aligned _ (by simp)]
  cases j <;> decide

def ControlData (b : Buffers) (m : Bytes) :=
  ∀ j : Field, wordAt m (j.ptr b) = (j.number b.q).toBitVec

theorem ControlData.start (g : Geometry p b) {word : Word} (fields : Inputs b word)
    (original : Views word m) : ControlData b m := by
  intro j
  rw [← original (j.ptr b) (subvalid g.state (j.range g))]
  cases j
  · exact fields.id
  · exact fields.code
  · exact fields.sent
  · exact fields.id
  · exact fields.code
  · exact fields.id
  · exact fields.rx

theorem ControlData.preserve (data : ControlData b m) (g : Geometry p b)
    (same : ∀ v : Address, b.state.Contains v → t v.toNat = m v.toNat) : ControlData b t :=
  fun j => (sameWord g.state (j.range g) same).trans (data j)

theorem ControlData.output (data : ControlData b m) (g : Geometry p b)
    {n : Nat} {xs : List UInt8} (fit : n + xs.length ≤ b.q.room)
    (put : Placed m t (b.atByte n) xs) : ControlData b t :=
  data.preserve g (fun v hit =>
    g.outsideWire fit put v ((List.pairwise_cons.mp g.apart).1 b.wire (by simp) v hit))

theorem Installed.field (bank : Installed p b m t slots) (g : Geometry p b)
    (data : ControlData b m) (j : Field) :
    wordAt t (j.ptr b) = (j.number b.q).toBitVec :=
  data.preserve g (fun _ => bank.state g) j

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

end Quic.StreamOut.Registered
