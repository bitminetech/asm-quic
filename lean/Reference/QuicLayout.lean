import EthLib.Base.ByteOrder
import Lean.Elab.Tactic.Omega

namespace Quic.Layout

abbrev Bytes := Nat → UInt8

def readWord (bytes : Bytes) (offset : Nat) : Nat :=
  EthLib.Base.ByteOrder.ofLE (Vector.ofFn fun i : Fin 8 => bytes (offset + i))

/-- Configuration rules and portable state constants from asm-quic
    c3ba146fb3891f5e8438655dad3038f0f37184d6, docs/reference/node.md,
    include/quic.inc and include/state.inc. -/
structure Config where
  size : Nat
  version : Nat
  keyType : Nat
  connections : Nat
  streams : Nat
  heapBytes : Nat
  idle : Nat
  handshake : Nat
  keepAlive : Nat
  maxData : Nat
  streamData : Nat
  maxStreams : Nat
  streamQueue : Nat
  flags : Nat
  sent : Nat
  keyUpdate : Nat

def configPrefix : Nat := 192

def config (bytes : Bytes) : Config :=
  let word := readWord bytes
  ⟨word 0, word 8, word 16, word 56, word 64, word 72, word 80, word 88, word 96,
   word 104, word 112, word 120, word 128, word 136, word 144, word 184⟩

def valid (c : Config) : Prop :=
  configPrefix ≤ c.size ∧ c.version = 1 ∧ (c.keyType = 1 ∨ c.keyType = 2) ∧
  (0 < c.connections ∧ c.connections < 2^16) ∧
  (0 < c.streams ∧ c.streams ≤ 2^20) ∧
  (2^16 ≤ c.heapBytes ∧ c.heapBytes ≤ 2^40 ∧ c.heapBytes &&& (c.heapBytes - 1) = 0) ∧
  c.idle < 2^40 ∧ (0 < c.handshake ∧ c.handshake < 2^40) ∧ c.keepAlive < 2^40 ∧
  c.maxData < 2^60 ∧ c.streamData < 2^60 ∧ c.maxStreams < 2^60 ∧
  0 < c.streamQueue ∧ c.flags ≤ 1 ∧ (16 ≤ c.sent ∧ c.sent ≤ 2^16) ∧
  c.keyUpdate < 2^23

instance (c : Config) : Decidable (valid c) := by unfold valid; infer_instance

structure Result where
  stateSize : Nat
  connectionOffset : Nat
  streamOffset : Nat
  heapOffset : Nat
  deriving DecidableEq, Repr

def resultSize : Nat := 32

def calculate (c : Config) : Result :=
  let connections := 1480
  let streams := connections + c.connections * 2520
  let streamEnd := streams + c.streams * 352
  let heap := ((streamEnd + 63) / 64) * 64
  ⟨heap + c.heapBytes, connections, streams, heap⟩

theorem layoutBounds (c : Config) (h : valid c) :
    let r := calculate c
    r.connectionOffset ≤ r.streamOffset ∧
    r.streamOffset + c.streams * 352 ≤ r.heapOffset ∧
    r.heapOffset % 64 = 0 ∧ r.heapOffset + c.heapBytes = r.stateSize ∧
    r.stateSize < 2^64 := by
  have hc := h.2.2.2.1.2
  have hs := h.2.2.2.2.1.2
  have hh := h.2.2.2.2.2.1.2.1
  dsimp [calculate]
  omega

inductive Outcome where
  | small
  | invalid
  | layout (value : Result)
  deriving DecidableEq, Repr

def evaluate (configExtent resultExtent : Nat) (bytes : Bytes) : Outcome :=
  if resultExtent < resultSize then .small
  else if configExtent < configPrefix then .invalid
  else
    let c := config bytes
    if valid c then .layout (calculate c) else .invalid

def status : Outcome → Nat
  | .small => 1
  | .invalid => 6
  | .layout _ => 0

def resultByte (value : Result) (offset : Nat) : UInt8 :=
  let word := match offset / 8 with
    | 0 => value.stateSize
    | 1 => value.connectionOffset
    | 2 => value.streamOffset
    | _ => value.heapOffset
  (EthLib.Base.ByteOrder.toLE 8 word).getD (offset % 8) 0

end Quic.Layout
