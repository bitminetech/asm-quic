import Expected.QuicFrameAckCosts
import Expected.QuicFrameAckExamples

namespace Quic.FrameAck.Registered
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile Load LoadPreserved)

open Quic.OnAck.Registered (Batch)
open Quic.StreamFree.Registered (wordAt)

def Effect (p : Profile) (b : Buffers) (a : OnAck.Registered.Buffers)
    (x : Packet) (d : Batch) (loss : DetectLoss.Expected.Input) (m t : Bytes) :=
  wordAt t b.result = cursor x.first x.result ∧
  wordAt t (b.result+8) = errorCode x.result ∧
  match x.result with
  | .ack _ q => DeliveredState p b a m t q d loss
  | _ => ∀ v : Address, b.state.Contains v → t v.toNat = m v.toNat

def InBounds (b : Buffers) (x : Packet) (m : Bytes) :=
  EndValid b ∧ x.Valid b m ∧ Bounded x.wire.length x.nextPN.toNat x.q.space.toNat x.result

structure Machine (p : Profile) where
  Guest : Type
  CPU : Type
  Trace : Type
  buffers : Guest → Buffers
  recovery : Guest → OnAck.Registered.Buffers
  packet : Guest → Packet
  bound : Guest → Nat
  batch : Guest → Batch
  detector : Guest → DetectLoss.Expected.Input
  initial : Guest → CPU
  memory : Guest → CPU → Bytes
  loaded : Load p → Guest → Prop
  returned : Guest → CPU → Prop
  checked : Guest → Trace → CPU → Prop
  count : Trace → Nat
  status : CPU → Option Address
  abi : Guest → CPU → Prop
  callees : Prop

variable {p : Profile} (m : Machine p)

def before (g : m.Guest) := m.memory g (m.initial g)

def Across (post : m.Guest → m.CPU → Prop) :=
  ∀ l g t, m.loaded l g → m.returned g t → post g t

def FirstReturn := ∀ l g, m.loaded l g →
  ∃ t, m.returned g t ∧ ∀ u, m.returned g u → t = u

def Covered := Across m fun g t =>
  Geometry p (m.buffers g) ∧ ∃ es, m.checked g es t ∧
    m.count es ≤ m.bound g

def Results := Across m fun g t =>
  m.status t = some 0 ∧ Effect p (m.buffers g) (m.recovery g)
    (m.packet g) (m.batch g) (m.detector g) (before m g) (m.memory g t)

def Limits := Across m fun g _ =>
  InBounds (m.buffers g) (m.packet g) (before m g)

def Frame := Across m fun g t =>
  ∀ v, untouched p (m.buffers g) v → m.memory g t v.toNat = before m g v.toNat

def Visible (g h : m.Guest) :=
  m.buffers g = m.buffers h ∧ m.recovery g = m.recovery h ∧
  m.packet g = m.packet h ∧ m.batch g = m.batch h ∧
  Shared p (m.buffers g) (m.recovery g) (m.packet g) (m.batch g)
    (before m g) (before m h) (m.detector g) (m.detector h)

def Agrees {α : Type} (project : m.Trace → α) :=
  ∀ l g t k h u, m.loaded l g → m.returned g t → m.loaded k h → m.returned h u →
    Visible m g h → ∃ es fs, m.checked g es t ∧ m.checked h fs u ∧
      m.status t = m.status u ∧ project es = project fs

def requirements : Requirements :=
  { Quic.Put24.Contract.requirements {
      image := fetchImage p
      loading := LoadPreserved p
      status := Results m
      capacity := Limits m
      output := Results m
      independence := Frame m ∧ Results m
      rollback := Results m
      commits := Results m ∧ Limits m
      footprint := Frame m ∧ Covered m
      abi := Across m m.abi
      execution := FirstReturn m ∧ Covered m
      trace := Agrees m id
      disclosure := Results m ∧ Frame m ∧ Agrees m id
      timing := ∀ price : m.Trace → Nat, Agrees m price
      interaction := Covered m
    } with
    calleePreconditions := m.callees ∧ Covered m ∧ Examples p
    resourceOwnership := Results m ∧ Frame m
    noDoubleRelease := Limits m }

end Quic.FrameAck.Registered
