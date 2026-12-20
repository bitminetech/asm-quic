import Expected.QuicOnClientHelloReader
import Expected.QuicOnClientHelloPublic
import Expected.QuicOnClientHelloDecoder
import Expected.QuicOnClientHelloProtocol

import Expected.QuicOnClientHelloSelection
import Expected.QuicOnClientHelloByteDecoder
import Expected.QuicOnClientHelloSignature

namespace Quic.OnClientHello.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.TPRead (Wire)
open Quic.TPRead.Registered (extent context state)

abbrev HandlerTrace :=
  Sum (List Rd16.TraceEvent) (Sum (List Rd8.TraceEvent)
    (Sum (List AlpnLibp2p.Access) (Sum (List SigalgsOk.Access) ReaderLog)))

def readerCost (log : ReaderLog) := TPRead.Registered.cost TPRead.Registered.steps log

def steps : HandlerTrace → Nat
  | .inl es => es.length
  | .inr (.inl es) => es.length
  | .inr (.inr (.inl es)) => es.length
  | .inr (.inr (.inr (.inl es))) => es.length
  | .inr (.inr (.inr (.inr log))) => readerCost log

def after (m : Bytes) (retry : Bool) (wire : Wire) : Bytes :=
  match prepare retry wire with
  | .error _ => m
  | .ok (_,xs) => TPRead.Registered.after m xs

def sessionImage (b : Buffers) (m : Bytes) : Option Selection → Bytes
  | none => m
  | some choice => selectedBytes b m choice

/-- The selection is the output of this invocation. No prior key is
    consumed. A failed invocation preserves every byte of the TLS block. -/
def outcome (b : Buffers) (m post : Bytes) (status : Nat) : Prop :=
  let record := view m b.connection
  let finalRecord := view post b.connection
  let wire := incomingWire b m
  let retry := sentRetry b m
  (∃ out, (status, State.mk (state finalRecord) out) =
      reference (context record) retry ⟨state record,none⟩ wire ∧
    ∀ v : Address, b.session.Contains v → post v.toNat = sessionImage b m out v.toNat) ∧
  ∀ i < extent, finalRecord i = after record retry wire i

structure Delivery (p : Profile) (b : Buffers) (initial post : Bytes) (status : Nat) : Prop where
  result : outcome b initial post status
  kept : ∀ v : Address, untouched p b v → post v.toNat = initial v.toNat
  rollback : status ≠ 0 → ∀ v : Address, ¬ (b.scratch p).Contains v → ¬ b.staging.Contains v →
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

end Quic.OnClientHello.Registered
