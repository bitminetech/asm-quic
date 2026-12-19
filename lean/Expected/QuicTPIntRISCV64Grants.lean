import Expected.QuicTPIntRISCV64Call

noncomputable section
namespace Quic.TPInt.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM

/-- Physical translation coherence. The payload is not part of the grant. -/
def Projects (m : LinuxMapping) (s : RAMMachine) (v phys : Address) : Prop :=
  ∀ i < 8, s.mem[(phys + BitVec.ofNat 64 i).toNat]? = some (m.byteAt (v + BitVec.ofNat 64 i))

def Separate (a b : Address) : Prop :=
  ∀ i < 8, ∀ j < 8, (a + BitVec.ofNat 64 i).toNat ≠ (b + BitVec.ofNat 64 j).toNat

/-- External mapping, permissions, alignment and CPU configuration for the call. -/
structure WidthGrant (s : RAMMachine) (base : Address) (v : SetupData)
    (c : Quic.Vlen.RISCV64.EntryContext) : Prop where
  platform : StableOrdinaryRAM c.initial c.mapping c.footprint c.scope
  wordRAM : StableWordRAM c.initial c.footprint
  codeScope : ∀ i ∈ Quic.Vlen.RISCV64.sites,
    c.scope (c.base + BitVec.ofNat 64 i) 4 (.InstructionFetch ()) ∧
    c.scope (c.base + BitVec.ofNat 64 i) 2 (.InstructionFetch ()) ∧
    c.scope (c.base + BitVec.ofNat 64 i + 2) 2 (.InstructionFetch ())
  inputScope : c.scope c.input 8 (.Load .Data)
  baseAligned : c.base.toNat % 2 = 0
  targetAligned : Sail.BitVec.access c.target 0 = 0#1
  stackAligned : c.stack.toNat % 16 = 0
  inputAligned : c.input.toNat % 8 = 0
  outputAligned : c.output.toNat % 8 = 0
  inputRegion : (Quic.Baseline.Region.mk c.input 8).Valid
  outputRegion : (Quic.Baseline.Region.mk c.output 8).Valid
  codeRegion : (Quic.Baseline.Region.mk c.base 48).Valid
  physicalRegion : (Quic.Baseline.Region.mk c.physical 8).Valid
  inputOutput : (Quic.Baseline.Region.mk c.input 8).Disjoint (Quic.Baseline.Region.mk c.output 8)
  codeOutput : (Quic.Baseline.Region.mk c.base 48).Disjoint (Quic.Baseline.Region.mk c.output 8)
  outputUnprotected : ∀ i < 8, ¬ c.footprint (c.physical + BitVec.ofNat 64 i).toNat
  misa : c.initial.regs.get? .misa = some 0x800000000014112d#64
  supervisor : c.initial.regs.get? .senvcfg = some 0#64
  machine : c.initial.regs.get? .menvcfg = some 0#64
  privilege : c.initial.regs.get? .cur_privilege = some .User
  statusReg : c.initial.regs.get? .mstatus = some c.status
  mp : _get_Mstatus_MPRV c.status = 0#1
  modeGrant : (translationMode .User).run c.initial = .ok c.mode c.initial
  unmasked : (transform_effective_address (.Virtaddr c.input) (.Load .Data)).run c.initial =
    .ok (.Virtaddr c.input) c.initial
  read : OrdinaryRead c.mapping c.initial c.input 8 (.Load .Data)
  write : OrdinaryWordWrite c.initial c.output c.physical
  fetchAt : ∀ offset ∈ Quic.Vlen.RISCV64.sites,
    InitialFetchGranules c.mapping c.initial (c.base + BitVec.ofNat 64 offset)
      (Quic.Vlen.RISCV64.halfword offset) (if offset = 46 then c.upper else Quic.Vlen.RISCV64.halfword (offset + 2))
  state : c.initial = afterCall (setupState s base v 6) base 0
  dest : c.base = callTarget base 0
  resume : c.target = callResume base 0
  input : c.input = v.valuePointer
  output : c.output = v.frame+136
  stack : c.stack = v.frame
  sharedValue : mappedBytes c.mapping v.valuePointer 8 = v.value

/-- External mapping, permissions, alignment and CPU configuration for the call. -/
structure WriterGrant (s : RAMMachine) (base : Address) (k : Fin 3) (v : WriterSetupData)
    (c : Quic.Vput.RISCV64.EntryContext) : Prop where
  platform : StableOrdinaryRAM c.initial c.mapping c.footprint c.scope
  wordRAM : StableWordRAM c.initial c.footprint
  codeScope : ∀ i ∈ Quic.Vput.RISCV64.sites,
    c.scope (c.base + BitVec.ofNat 64 i) 4 (.InstructionFetch ()) ∧
    c.scope (c.base + BitVec.ofNat 64 i) 2 (.InstructionFetch ()) ∧
    c.scope (c.base + BitVec.ofNat 64 i + 2) 2 (.InstructionFetch ())
  inputScope : c.scope c.input 8 (.Load .Data)
  capacityScope : c.scope c.capacity 8 (.Load .Data)
  baseAligned : c.base.toNat % 2 = 0
  targetAligned : Sail.BitVec.access c.target 0 = 0#1
  stackAligned : c.stack.toNat % 16 = 0
  inputAligned : c.input.toNat % 8 = 0
  capacityAligned : c.capacity.toNat % 8 = 0
  outputAligned : c.output.toNat % 8 = 0
  inputRegion : (Quic.Baseline.Region.mk c.input 8).Valid
  capacityRegion : (Quic.Baseline.Region.mk c.capacity 8).Valid
  outputRegion : (Quic.Baseline.Region.mk c.output 16).Valid
  codeRegion : (Quic.Baseline.Region.mk c.base 82).Valid
  physicalRegion : (Quic.Baseline.Region.mk c.physical 16).Valid
  inputOutput : (Quic.Baseline.Region.mk c.input 8).Disjoint ⟨c.output, 16⟩
  capacityOutput : (Quic.Baseline.Region.mk c.capacity 8).Disjoint ⟨c.output, 16⟩
  codeOutput : (Quic.Baseline.Region.mk c.base 82).Disjoint ⟨c.output, 16⟩
  outputUnprotected : ∀ i < 16, ¬ c.footprint (c.physical + BitVec.ofNat 64 i).toNat
  misa : c.initial.regs.get? .misa = some 0x800000000014112d#64
  supervisor : c.initial.regs.get? .senvcfg = some 0#64
  machine : c.initial.regs.get? .menvcfg = some 0#64
  privilege : c.initial.regs.get? .cur_privilege = some .User
  statusReg : c.initial.regs.get? .mstatus = some c.status
  mp : _get_Mstatus_MPRV c.status = 0#1
  modeGrant : (translationMode .User).run c.initial = .ok c.mode c.initial
  unmaskedInput : (transform_effective_address (.Virtaddr c.input) (.Load .Data)).run c.initial =
    .ok (.Virtaddr c.input) c.initial
  unmaskedCapacity : (transform_effective_address (.Virtaddr c.capacity) (.Load .Data)).run c.initial =
    .ok (.Virtaddr c.capacity) c.initial
  readInput : OrdinaryRead c.mapping c.initial c.input 8 (.Load .Data)
  readCapacity : OrdinaryRead c.mapping c.initial c.capacity 8 (.Load .Data)
  writeWidth : OrdinaryWordWrite c.initial c.output c.physical
  writeByte : ∀ i < 8, OrdinaryByteWrite c.initial (Quic.Vput.wireAddress c.output i) (Quic.Vput.wireAddress c.physical i)
  fetchAt : ∀ offset ∈ Quic.Vput.RISCV64.sites,
    InitialFetchGranules c.mapping c.initial (c.base + BitVec.ofNat 64 offset)
      (Quic.Vput.RISCV64.halfword offset) (if offset = 80 then c.upper else Quic.Vput.RISCV64.halfword (offset + 2))
  state : c.initial = afterCall (writerState s base k v 7) base (writerCallIndex k)
  dest : c.base = callTarget base (writerCallIndex k)
  resume : c.target = callResume base (writerCallIndex k)
  input : c.input = v.sp+144
  capacity : c.capacity = v.sp+152
  output : c.output = v.sp+160
  stack : c.stack = v.sp
  valueMap : Projects c.mapping c.initial c.input v.valuePhysical
  capMap : Projects c.mapping c.initial c.capacity v.capacityPhysical
  vc : Separate v.valuePhysical v.capacityPhysical
  vd : Separate v.valuePhysical v.cursorPhysical
  cd : Separate v.capacityPhysical v.cursorPhysical

end Quic.TPInt.RISCV64
