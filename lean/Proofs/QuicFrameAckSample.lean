import Proofs.QuicFrameAckExample
import Proofs.QuicOnAckExampleData

namespace Quic.FrameAck.Registered.Example
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.Put24.Contract (Profile)
open Quic.StreamFree.Registered (wordAt)
open Quic.OnAck.Registered (Batch)

set_option maxRecDepth 40000
set_option maxHeartbeats 5000000

inductive Mode where
  | simple | multiple | cut | bad | high
  deriving DecidableEq

def pkt (mode : Mode) : Packet where
  q := ⟨0,if mode = .multiple then 3 else 2,if mode = .cut then 8 else 0⟩
  nextPN := 3
  exponent := 0
  wire := match mode with
    | .simple => [0,0,0,0,0,0,0,0,0,0]
    | .multiple => [2,0,1,0,0,0,0,0,0,0]
    | .cut => [0,0]
    | .bad => [0,0,0,1,0,0,0,0,0,0]
    | .high => [3,0,0,0,0,0,0,0,0,0]

def expected : Mode → Outcome
  | .simple => .ack 4 ⟨0,0,[⟨0,0⟩]⟩
  | .multiple => .ack 9 ⟨0,0,[⟨2,2⟩,⟨0,0⟩]⟩
  | .cut => .truncated
  | .bad => .frameEncoding 4
  | .high => .protocolViolation 3

def data (mode : Mode) (secret : Bool) (i : Nat) : UInt8 :=
  if i = 1 then 32 else
  if i = 912 ∨ i = 0x3000 then 200 else
  if i = 913 ∨ i = 0x3001 then 5 else
  if i = 920 ∨ i = 1484 then 1 else
  if i = 1504 then (if secret then 47 else 24) else
  if i = 1832 then 3 else
  if i = 1840 then 2 else
  if i = 0x3010 then (if mode = .multiple then 3 else 2) else
  if i = 0x3018 ∧ mode = .cut then 8 else
  if i = 0x3020 then 10 else
  if i = 0x4000 then (if mode = .multiple then 2 else if mode = .high then 3 else 0) else
  if (i = 0x4002 ∧ mode = .multiple) ∨ (i = 0x4003 ∧ mode = .bad) then 1 else
  if i = 0x5000 ∨ i = 0x5001 then 48 else
  if 0x5008 ≤ i ∧ secret then 121 else 0

def mem (mode : Mode) (secret : Bool) : Bytes :=
  fun i => data mode secret (i - 0x1000000)

def batch (mode : Mode) : Batch where
  q := ⟨0,if mode = .multiple then 2 else 1,0⟩
  k := .initial
  ranges := if mode = .multiple then [⟨2,2⟩,⟨0,0⟩] else [⟨0,0⟩]
  hist := []
  ring := ⟨0,0,0,0,0⟩
  rows := []

theorem decoded (j : Mode) : (pkt j).result = expected j := by
  cases j <;> decide +kernel

theorem valid (p : Profile) (j : Mode) (s : Bool) :
    (pkt j).Valid (layout p) (mem j s) := by
  constructor
  · constructor <;> simp only [layout] <;> cases j <;> cases s <;> decide +kernel
  · cases j <;> decide
  · cases j <;> decide
  · simp only [layout];cases j <;> decide
  · simp only [layout];cases j <;> decide
  · change bytesAt (layout .linuxRV) (mem j s) (pkt j).first = _
    cases j <;> cases s <;> decide +kernel
  · change wordAt (mem j s) ((pkt j).nextAddress (layout .linuxRV)) = _
    cases j <;> cases s <;> decide +kernel
  · change wordAt (mem j s) (0x1000000+1480+2088) = _
    cases j <;> cases s <;> decide +kernel
  · cases j <;> decide
  · change wordAt (mem j s) 0x1005000 = 12336
    cases j <;> cases s <;> decide +kernel

end Quic.FrameAck.Registered.Example
