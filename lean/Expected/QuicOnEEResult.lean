import Expected.QuicOnEEReader
import Expected.QuicOnEEPublic
import Expected.QuicOnEEDecoder
import Expected.QuicOnEEProtocol

namespace Quic.OnEE.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.TPRead (Wire)
open Quic.TPRead.Registered (extent context state)

abbrev HandlerTrace :=
  Sum (List Rd16.TraceEvent) (Sum (List AlpnLibp2p.Access) ReaderLog)

def readerCost (log : ReaderLog) := TPRead.Registered.cost TPRead.Registered.steps log

def steps : HandlerTrace → Nat
  | .inl es => es.length
  | .inr (.inl es) => es.length
  | .inr (.inr log) => readerCost log

def after (m : Bytes) (wire : Wire) : Bytes :=
  match parameters wire with
  | .error _ => m
  | .ok xs => TPRead.Registered.after m xs

def outcome (m post : Bytes) (wire : Wire) (status : Nat) : Prop :=
  (status,state post) = reference (context m) (state m) wire ∧
  ∀ i < extent, post i = after m wire i

structure Delivery (p : Profile) (b : Buffers) (initial post : Bytes) (status : Nat) : Prop where
  result : outcome (view initial b.connection) (view post b.connection)
    (incomingWire b initial) status
  kept : ∀ v : Address, untouched p b v → post v.toNat = initial v.toNat
  rollback : status ≠ 0 → ∀ v : Address, ¬ (b.scratch p).Contains v → ¬ b.alpn.Contains v →
    post v.toNat = initial v.toNat

structure Completed {S : Type} (cpu : Engine S) (p : Profile) (b : Buffers) (c : Children S)
    (mem : S → Bytes) (abi : S → Prop) (result : S → Address → Prop)
    (initial : S) (log : List (Observation c.Log)) (status : Nat) (t : S) : Prop where
  route : Route cpu p b c log initial t
  first : First cpu p b c initial t
  unique : ∀ u, First cpu p b c initial u → t = u
  restored : abi t
  returned : result t (BitVec.ofNat 64 status)
  delivered : Delivery p b (mem initial) (mem t) status

end Quic.OnEE.Registered
