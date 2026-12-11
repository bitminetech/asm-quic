import Expected.QuicTPIntARM64Stage

namespace Quic.TPInt.ARM64

open Arm64
open Linked (Word)

def bridgeStart : Fin 4 → Nat
  | ⟨0, _⟩ => 15
  | ⟨1, _⟩ => 35
  | ⟨2, _⟩ => 54
  | _ => 73

def bridgeEnd (bridge : Fin 4) : Nat := bridgeStart bridge + if bridge = 0 then 2 else 1

def stageArgument : Fin 4 → State → Word
  | ⟨0, _⟩, s => ptr s 20
  | ⟨1, _⟩, s => s.mem.read64 (s.sp + 24)
  | ⟨2, _⟩, s => ptr s 19
  | _, s => s.sp

def bridgeTrace : Word → Fin 4 → State → List Observation
  | base, ⟨0, _⟩, _ => [⟨addr base 15, [], []⟩, ⟨addr base 16, [], []⟩]
  | base, ⟨1, _⟩, s => [⟨addr base 35, [(s.sp + 24, 8)], []⟩]
  | base, ⟨2, _⟩, _ => [⟨addr base 54, [], []⟩]
  | base, _, _ => [⟨addr base 73, [], []⟩]

def StageBridgeExpected : Prop :=
  ∀ (base : Word) (bridge : Fin 4) (s : State),
    HasImage base s.mem → s.pc = addr base (bridgeStart bridge) →
    s.status = .Running →
    (bridge = 1 → s.spAligned = true ∧ s.mem.canRead (s.sp + 24) 8 = true) →
    ∃ t, Fetched base s (bridgeTrace base bridge s) t ∧
      t.pc = addr base (bridgeEnd bridge) ∧ t.status = .Running ∧ t.mem = s.mem ∧
      t.sp = s.sp ∧ ptr t 0 = (if bridge = 0 then s.sp else ptr s 0) ∧
      ptr t 1 = stageArgument bridge s ∧
      (∀ i : BitVec 5, 2 ≤ i.toNat → ptr t i = ptr s i)

end Quic.TPInt.ARM64
