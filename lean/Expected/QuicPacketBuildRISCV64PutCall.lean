import Expected.QuicVputRISCV64Baseline
import Expected.QuicPacketBuildVarint
import Expected.QuicPacketBuildRISCV64Platform

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.PacketBuild.Registered

def putCode (b : Buffers) : Region := ⟨b.child .varint,84⟩


open Quic.RISCV64.WordRAM

/-- Protect the child text, translation data and the two initialized words
    for the duration of a single call. The output is outside this footprint. -/
def putScope (j : VarField) (b : Buffers) (v : Address) (n : Nat) : MemoryAccessType mem_payload → Prop
  | .InstructionFetch _ => (∃ i ∈ Vput.RISCV64.sites,
      let pc := b.child .varint + BitVec.ofNat 64 i
      (v = pc ∧ (n = 4 ∨ n = 2)) ∨ (v = pc + 2 ∧ n = 2)) ∨
      (n = Vput.Registered.callExtent .linuxRV ∧ inside (b.code .linuxRV) v n)
  | .Load .Data => (v = VarField.input .linuxRV b ∨ v = VarField.cap .linuxRV b) ∧ n = 8
  | _ => False

structure PutImage (a : Invocation) where
  valid : (putCode a.b).Valid
  stack : (a.b.stack .linuxRV).Disjoint (putCode a.b)
  separate : (a.b.code .linuxRV).Disjoint (putCode a.b)

  aligned : (a.b.child .varint).toNat % 4 = 0
  protectedBytes : VarField → Nat → Prop
  physicalValid : ∀ (j : VarField), (Region.mk (a.physical (VarField.out .linuxRV a.b)) 16).Valid
  reserve : ∀ (j : VarField), ∀ i < 16, ¬ protectedBytes j (a.physical (VarField.out .linuxRV a.b + BitVec.ofNat 64 i)).toNat
  contiguous : ∀ (j : VarField), ∀ i < 16, a.physical (VarField.out .linuxRV a.b + BitVec.ofNat 64 i) =
    a.physical (VarField.out .linuxRV a.b) + BitVec.ofNat 64 i
  stable : ∀ (j : VarField), ∀ s, PlatformFrame a s → StableOrdinaryRAM s (mapping a s) (protectedBytes j) (putScope j a.b)
  word : ∀ (j : VarField), ∀ s, PlatformFrame a s → StableWordRAM s (protectedBytes j)
  fetch : ∀ s, PlatformFrame a s → ∀ off ∈ Vput.RISCV64.sites,
    InitialFetchGranules (mapping a s) s (a.b.child .varint + BitVec.ofNat 64 off)
      (Vput.RISCV64.halfword off)
      (if off = 80 then 0x0001 else Vput.RISCV64.halfword (off + 2))
  read : ∀ (j : VarField), ∀ s, PlatformFrame a s → ∀ v, v = VarField.input .linuxRV a.b ∨ v = VarField.cap .linuxRV a.b →
    OrdinaryRead (mapping a s) s v 8 (.Load .Data)

def putContext (j : VarField) (a : Invocation) (z : PutImage a) (s : RAMMachine)
    (status : BitVec 64) (mode : SATPMode) : Vput.RISCV64.EntryContext where
  mapping := mapping a s
  footprint := z.protectedBytes j
  scope := putScope j a.b
  initial := s
  base := a.b.child .varint
  input := VarField.input .linuxRV a.b
  capacity := VarField.cap .linuxRV a.b
  output := VarField.out .linuxRV a.b
  physical := a.physical (VarField.out .linuxRV a.b)
  stack := a.b.fp .linuxRV - BitVec.ofNat 64 (Profile.stack .linuxRV)
  target := reg s .x1
  upper := 0x0001
  status := status
  mode := mode

abbrev PutLog := List Vput.RISCV64.Observation

/-- Fuel is computed using the actual input and capacity pointers.
    The caller's choice of field is only used in the witness. -/
def putRun (a : Invocation) (s t : RAMMachine) :=
  ∃ c : Vput.RISCV64.EntryContext, ∃ es, c.initial = s ∧ c.mapping = mapping a s ∧
    c.input = reg s .x10 ∧ c.capacity = reg s .x11 ∧ Vput.RISCV64.final c = .ok (some es) t

def varintChildren (a : Invocation) (z : PutImage a) (rest : Children RAMMachine) :=
  withVarint (α := PutLog) rest (putRun a)
    (fun s t es => ∃ j status mode,
      let c := putContext j a z s status mode
      Vput.RISCV64.LoadedEntry (a.calls (j.site .linuxRV)) c ∧ Vput.RISCV64.final c = .ok (some es) t ∧
      Vput.RISCV64.ObservationsAllowed (a.b.child .varint) c es ∧ Vput.RISCV64.fuel c ≤ 62)

end Quic.PacketBuild.RISCV64
