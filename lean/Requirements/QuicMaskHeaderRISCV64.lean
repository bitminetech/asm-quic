import Models.QuicMaskHeaderRISCV64
import Proofs.Baseline
import Requirements.QuicMaskHeader

noncomputable section

namespace Quic.MaskHeader.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

def modifiedRegister (r : Register) : Prop :=
  r = .PC ∨ r = .nextPC ∨ r = .x5 ∨ r = .x6 ∨ r = .x7 ∨ r = .x10 ∨ r = .x28

structure Context where
  initial : RAMMachine
  mapping : LinuxMapping
  footprint : Nat → Prop
  base : Address
  window : Address
  width : Address
  mask : Address
  physical : Address
  target : Address
  stack : Address
  upper : BitVec 16
  status : BitVec 64
  mode : SATPMode

def input (c : Context) : Fin 3 → Address
  | 0 => c.window
  | 1 => c.width
  | _ => c.mask

def frames (c : Context) (s : RAMMachine) : Prop :=
  (∀ r, ¬ modifiedRegister r → s.regs.get? r = c.initial.regs.get? r) ∧
  (∀ address, c.footprint address → s.mem[address]? = c.initial.mem[address]?)

def nextHalf (c : Context) (offset : Nat) : BitVec 16 :=
  if offset + 2 = bytes.length then c.upper else halfword (offset + 2)

/-- Linux ordinary RAM and translation grants transport across writes to the
leaf's volatile registers and physical result bytes. -/
structure StableAccess (c : Context) : Prop where
  fetch : ∀ s, frames c s → ∀ offset ∈ sites,
    InitialFetchGranules c.mapping c.initial (c.base + BitVec.ofNat 64 offset)
      (halfword offset) (nextHalf c offset) →
    InitialFetchGranules c.mapping s (c.base + BitVec.ofNat 64 offset) (halfword offset) (nextHalf c offset)
  load : ∀ s, frames c s → ∀ i,
    OrdinaryRead c.mapping c.initial (input c i) 8 (.Load .Data) →
    OrdinaryRead c.mapping s (input c i) 8 (.Load .Data)
  write : ∀ s, frames c s → OrdinaryWordWrite c.initial c.window c.physical →
    OrdinaryWordWrite s c.window c.physical
  loadAddress : ∀ s, frames c s → ∀ i,
    (transform_effective_address (.Virtaddr (input c i)) (.Load .Data)).run c.initial =
      .ok (.Virtaddr (input c i)) c.initial →
    (transform_effective_address (.Virtaddr (input c i)) (.Load .Data)).run s =
      .ok (.Virtaddr (input c i)) s
  mode : ∀ s, frames c s → (translationMode .User).run c.initial = .ok c.mode c.initial →
    (translationMode .User).run s = .ok c.mode s

structure Entry (c : Context) : Prop where
  platform : StableAccess c
  pc : c.initial.regs.get? .PC = some c.base
  windowReg : c.initial.regs.get? .x10 = some c.window
  widthReg : c.initial.regs.get? .x11 = some c.width
  maskReg : c.initial.regs.get? .x12 = some c.mask
  link : c.initial.regs.get? .x1 = some c.target
  stackReg : c.initial.regs.get? .x2 = some c.stack
  codeAligned : c.base.toNat % 2 = 0
  returnAligned : Sail.BitVec.access c.target 0 = 0#1
  stackAligned : c.stack.toNat % 16 = 0
  inputsAligned : ∀ i, (input c i).toNat % 8 = 0
  inputRegions : ∀ i, (Quic.Baseline.Region.mk (input c i) 8).Valid
  codeRegion : (Quic.Baseline.Region.mk c.base bytes.length).Valid
  physicalRegion : (Quic.Baseline.Region.mk c.physical 8).Valid
  inputOutput : ∀ i, i ≠ 0 → (Quic.Baseline.Region.mk (input c i) 8).Disjoint (Quic.Baseline.Region.mk c.window 8)
  codeOutput : (Quic.Baseline.Region.mk c.base bytes.length).Disjoint (Quic.Baseline.Region.mk c.window 8)
  physicalOutput : ∀ i < 8, ¬ c.footprint (c.physical + BitVec.ofNat 64 i).toNat
  misa : c.initial.regs.get? .misa = some 0x800000000014112d#64
  supervisor : c.initial.regs.get? .senvcfg = some 0#64
  machine : c.initial.regs.get? .menvcfg = some 0#64
  user : c.initial.regs.get? .cur_privilege = some .User
  statusReg : c.initial.regs.get? .mstatus = some c.status
  mprv : _get_Mstatus_MPRV c.status = 0#1
  mode : (translationMode .User).run c.initial = .ok c.mode c.initial
  unmasked : ∀ i, (transform_effective_address (.Virtaddr (input c i)) (.Load .Data)).run c.initial =
    .ok (.Virtaddr (input c i)) c.initial
  read : ∀ i, OrdinaryRead c.mapping c.initial (input c i) 8 (.Load .Data)
  write : OrdinaryWordWrite c.initial c.window c.physical
  fetchAt : ∀ i ∈ sites, InitialFetchGranules c.mapping c.initial (c.base + BitVec.ofNat 64 i)
    (halfword i) (nextHalf c i)
  widthValid : ValidWidth (mappedBytes c.mapping c.width 8)

def resultWord (c : Context) : Address :=
  referenceWord (mappedBytes c.mapping c.window 8) (mappedBytes c.mapping c.width 8)
    (mappedBytes c.mapping c.mask 8)

def fixedTrace (c : Context) : List Event :=
  sites.map fun i =>
    (c.base + BitVec.ofNat 64 i,
     match i with
     | 0 => some (c.window, 8)
     | 4 => some (c.width, 8)
     | 36 => some (c.mask, 8)
     | _ => none,
     if i = 48 then some (c.window, 8) else none)

def NormalReturn (c : Context) (s : RAMMachine) : Prop :=
  s.regs.get? .PC = some c.target ∧ s.regs.get? .x10 = some 0 ∧ frames c s

def Contract : Prop := ∀ c, Entry c →
  ∃ s, (run sites.length).run c.initial = .ok (some (fixedTrace c)) s ∧
    s.mem = (patchWord c.initial c.physical (resultWord c)).mem ∧ NormalReturn c s

def SamePublicInputs (c d : Context) : Prop :=
  c.base = d.base ∧ (∀ i, input c i = input d i) ∧ c.target = d.target

def PublicTrace : Prop := ∀ c d, Entry c → Entry d → SamePublicInputs c d →
  ∃ c' d' trace, (run sites.length).run c.initial = .ok (some trace) c' ∧
    (run sites.length).run d.initial = .ok (some trace) d' ∧ NormalReturn c c' ∧ NormalReturn d d'

end Quic.MaskHeader.RISCV64
