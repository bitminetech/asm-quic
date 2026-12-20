import Proofs.QuicStreamOutWriterPost

namespace Quic.StreamOut.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc.Registered (offset_nat offset_in inside_offset)
open Quic.StreamFree.Registered (wordAt submem subvalid)
open Quic.StreamFrame.Registered (Effect address_add)
open Quic.StreamRead (address)

variable {p : Profile} {b : Buffers} {layout : WriterMap p} {calls : Calls p}
    {q : State} {job : Transfer} {orig m t u : Bytes} {r : StreamFrame.Result}
    {slots : List (Nat × Address)} {i : Nat}

inductive Selector where
  | lost
  | finish
  | fresh
  deriving DecidableEq

def Selector.word : Selector → Address
  | .lost => 0
  | .finish => 1
  | .fresh => 2

theorem Geometry.spaceValue (g : Geometry p b) {prior current : Word}
    (old : Views prior orig) (now : Views current t) (fields : Inputs b prior)
    (data : DataView p b orig m q) (bank : Installed p b m t slots) :
    current (b.request+16) = b.gate.spaceFlags.toBitVec := by
  have hit := g.requestRead (d := 16) (by decide)
  have fit : (b.request+16).toNat+8 ≤ 2^64 := subvalid g.args hit
  rw [now _ fit,← fields.space,old _ fit]
  exact (bank.argument g (d := 16) (by decide)).trans
    (sameWord g.args hit (fun v live => data.keep v
      (g.protectedRead (r := b.args) (by simp [Buffers.inputs]) live)))

theorem connDelta (b : Buffers) :
    b.connection - b.arena = BitVec.ofNat 64 b.connOffset := by
  rw [Buffers.connection,BitVec.add_comm,BitVec.add_sub_cancel]

end Quic.StreamOut.Registered
