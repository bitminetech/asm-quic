import Expected.QuicStreamFreeExecution

namespace Quic.StreamFree.Registered

open Quic.Baseline
open Quic.Put24.Contract (Load Profile)

open Quic.HeapAlloc (Bytes)

/-- PC and retirement are read directly from the machine. The mapping
    from architectural memory to state bytes is fixed at invocation. -/
structure Machine (profile : Profile) (A S : Type) where
  cpu : Engine S
  initial : A → S
  buffers : A → Buffers
  entry : Load profile → A → Prop
  check : A → Part → S → Prop
  memory : A → S → Bytes
  input : ∀ a, Resources (memory a (initial a)) (buffers a)
  status : S → BitVec 64
  abi : Load profile → A → S → Prop

variable {profile : Profile} {A S : Type}

def Machine.model (m : Machine profile A S) : Model profile where
  Initial := A
  Final := S
  entry := m.entry
  run _ a es r := Runs m.cpu profile (m.buffers a) (m.initial a) es r
  buffers := m.buffers
  before a := m.memory a (m.initial a)
  after := m.memory
  input := m.input
  status := m.status
  abi := m.abi
  callsValid _ a es r := Path m.cpu profile (m.buffers a) (m.check a) es (m.initial a) r

end Quic.StreamFree.Registered
