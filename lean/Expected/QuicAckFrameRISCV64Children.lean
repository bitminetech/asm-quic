import Expected.QuicVputRISCV64Baseline
import Expected.QuicAckFrameData
import Expected.QuicAckFrameRISCV64Platform

noncomputable section
namespace Quic.AckFrame.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.AckFrame.Registered

def putCode (b : Buffers) : Region := ⟨b.child .put,84⟩


open Quic.RISCV64.WordRAM

/-- Protect the child text, translation data and the two initialized words
    for the duration of a single call. The output is outside this footprint. -/
def putScope (b : Buffers) (v : Address) (n : Nat) : MemoryAccessType mem_payload → Prop
  | .InstructionFetch _ => (∃ i ∈ Vput.RISCV64.sites,
      let pc := b.child .put + BitVec.ofNat 64 i
      (v = pc ∧ (n = 4 ∨ n = 2)) ∨ (v = pc + 2 ∧ n = 2)) ∨
      (n = Vput.Registered.callExtent .linuxRV ∧ inside (b.code .linuxRV) v n)
  | .Load .Data => (v = b.work .linuxRV ∨ v = b.work .linuxRV + 8) ∧ n = 8
  | _ => False

structure Environment (a : Invocation) where
  valid : (putCode a.b).Valid
  answer : a.b.output.Disjoint (putCode a.b)
  state : a.b.arena.Disjoint (putCode a.b)
  stack : (a.b.stack .linuxRV).Disjoint (putCode a.b)
  separate : (a.b.code .linuxRV).Disjoint (putCode a.b)

  aligned : (a.b.child .put).toNat % 4 = 0
  protectedBytes : Nat → Prop
  physicalValid : (Region.mk (a.physical (a.b.work .linuxRV + 16)) 16).Valid
  reserve : ∀ i < 16, ¬ protectedBytes (a.physical (a.b.work .linuxRV + 16 + BitVec.ofNat 64 i)).toNat
  contiguous : ∀ i < 16, a.physical (a.b.work .linuxRV + 16 + BitVec.ofNat 64 i) =
    a.physical (a.b.work .linuxRV + 16) + BitVec.ofNat 64 i
  stable : ∀ s, PlatformFrame a s → StableOrdinaryRAM s (mapping a s) protectedBytes (putScope a.b)
  word : ∀ s, PlatformFrame a s → StableWordRAM s protectedBytes
  fetch : ∀ s, PlatformFrame a s → ∀ off ∈ Vput.RISCV64.sites,
    InitialFetchGranules (mapping a s) s (a.b.child .put + BitVec.ofNat 64 off)
      (Vput.RISCV64.halfword off)
      (if off = 80 then 0x0001 else Vput.RISCV64.halfword (off + 2))
  read : ∀ s, PlatformFrame a s → ∀ v, v = a.b.work .linuxRV ∨ v = a.b.work .linuxRV + 8 →
    OrdinaryRead (mapping a s) s v 8 (.Load .Data)

def putContext (a : Invocation) (z : Environment a) (s : RAMMachine)
    (status : BitVec 64) (mode : SATPMode) : Vput.RISCV64.EntryContext where
  mapping := mapping a s
  footprint := z.protectedBytes
  scope := putScope a.b
  initial := s
  base := a.b.child .put
  input := a.b.work .linuxRV
  capacity := a.b.work .linuxRV + 8
  output := a.b.work .linuxRV + 16
  physical := a.physical (a.b.work .linuxRV + 16)
  stack := a.b.childSP .linuxRV
  target := reg s .x1
  upper := 0x0001
  status := status
  mode := mode

structure Guest where
  call : Invocation
  env : Environment call
  job : Input

def Admitted (l : Load .linuxRV) (g : Guest) :=
  Loaded l g.call ∧ Inputs g.call.b (mappedBytesView g.call.physical g.call.initial) g.job

abbrev CallLog := List Vput.RISCV64.Observation

def charge (_ : CallLog) : Nat := 62

def children (a : Invocation) (z : Environment a) : Children RAMMachine where
  Log := CallLog

  run _ s t := ∃ status mode es, Vput.RISCV64.final (putContext a z s status mode) = .ok (some es) t
  witness _ s t es := ∃ k status mode,
    let c := putContext a z s status mode
    Vput.RISCV64.LoadedEntry (a.calls k) c ∧ Vput.RISCV64.final c = .ok (some es) t ∧
    Vput.RISCV64.ObservationsAllowed (a.b.child .put) c es ∧ Vput.RISCV64.fuel c ≤ charge es

end Quic.AckFrame.RISCV64
