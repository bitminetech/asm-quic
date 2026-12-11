import Models.QuicStreamFindRISCV64
import Models.RISCV64WordRAM

namespace Quic.StreamFind.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM

def Scratch (r : Register) : Prop :=
  r = .PC ∨ r = .nextPC ∨ r = .x5 ∨ r = .x6 ∨ r = .x7 ∨
  r = .x10 ∨ r = .x12 ∨ r = .x28 ∨ r = .x29 ∨ r = .x30

def ControlsAgree (s t : RAMMachine) : Prop :=
  ∀ r, ¬ Scratch r → s.regs.get? r = t.regs.get? r

def Frame (footprint : Nat → Prop) (s t : RAMMachine) : Prop :=
  ControlsAgree s t ∧ ∀ i, footprint i → s.mem[i]? = t.mem[i]?

/-- Platform contract for the leaf's immutable mappings and ordinary RAM.
The protected physical region includes the address-translation data and all
bytes backing the input and code grants. The output must not alias any byte
in that region. The OS establishes these grants and excludes concurrent
mutation for the duration of the call. -/
structure StableRAM (mapping : LinuxMapping) (footprint : Nat → Prop)
    (scope : Address → Nat → MemoryAccessType mem_payload → Prop) : Prop where
  read : ∀ {s t address width access}, Frame footprint s t →
    scope address width access → OrdinaryRead mapping s address width access →
    OrdinaryRead mapping t address width access
  transformLoad : ∀ {s t address}, ControlsAgree s t →
    (transform_effective_address (.Virtaddr address) (.Load .Data)).run s =
      .ok (.Virtaddr address) s →
    (transform_effective_address (.Virtaddr address) (.Load .Data)).run t =
      .ok (.Virtaddr address) t
  userMode : ∀ {s t mode}, ControlsAgree s t →
    (translationMode .User).run s = .ok mode s →
    (translationMode .User).run t = .ok mode t
  write : ∀ {s t address physical}, Frame footprint s t →
    Quic.RISCV64.WordRAM.OrdinaryWordWrite s address physical →
    Quic.RISCV64.WordRAM.OrdinaryWordWrite t address physical

def siteHalf (offset : Nat) : BitVec 16 :=
  ((fetchImage .linuxRV)[offset + 1]!).toBitVec ++ ((fetchImage .linuxRV)[offset]!).toBitVec

def Encoding.fetchResult : Encoding → FetchResult
  | .full word => .F_Base word
  | .compressed half => .F_RVC half

def Encoding.width : Encoding → Nat
  | .full _ => 4
  | .compressed _ => 2

end Quic.StreamFind.RISCV64
