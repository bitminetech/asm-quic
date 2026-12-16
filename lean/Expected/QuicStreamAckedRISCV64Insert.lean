import Expected.QuicStreamAckedRISCV64Entry
import Expected.QuicStreamAckedInsert
import Models.QuicRangesAddRISCV64

noncomputable section

namespace Quic.StreamAcked.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

abbrev insertModel := RangesAdd.RISCV64.registered

def listPtr (a : Invocation) := (buffers a).listPtr
  (request (mappedBytesView a.physical a.initial) (buffers a)).stream

def insertCall (a : Invocation) (s : RAMMachine) : RangesAdd.RISCV64.Invocation :=
  ⟨s,fun v => some (a.physical v),mapping a,a.footprint,listPtr a,
    (buffers a).arg .linuxRV,a.physical (listPtr a)⟩

def insertCode (l : Load .linuxRV) : Region :=
  ⟨l.actualEntry,RangesAdd.RISCV64.image.length⟩

structure InsertEnv {l : Load .linuxRV} (a : Invocation) (d : Children l) : Prop where
  valid : ∀ b, (insertCode (d.load (addSite b))).Valid
  state : ∀ b, (buffers a).ram.Disjoint (insertCode (d.load (addSite b)))
  stack : ∀ b, ((buffers a).stackRead .linuxRV).Disjoint (insertCode (d.load (addSite b)))
  separate : ∀ b, ((buffers a).code .linuxRV).Disjoint (insertCode (d.load (addSite b)))
  listValid : (Region.mk (a.physical (listPtr a)) 104).Valid
  listLinear : ∀ i < 104, a.physical (listPtr a + BitVec.ofNat 64 i) =
    a.physical (listPtr a) + BitVec.ofNat 64 i
  listCount : ∀ s, CallFrame a s →
    OrdinaryByteWrite s (listPtr a) (a.physical (listPtr a))
  listWords : ∀ s, CallFrame a s → ∀ i, i+8 ≤ 104 → i % 8 = 0 →
    Quic.RISCV64.WordRAM.OrdinaryWordWrite s (listPtr a + BitVec.ofNat 64 i)
      (a.physical (listPtr a) + BitVec.ofNat 64 i)
  fetch : ∀ b s, CallFrame a s → ∀ off ∈ RangesAdd.RISCV64.offsets,
    InitialFetchGranules (mapping a s) s
      (RangesAdd.RISCV64.atOffset (d.load (addSite b)).actualEntry off)
      (RangesAdd.RISCV64.halfword off) (RangesAdd.RISCV64.halfword (off+2))

end Quic.StreamAcked.RISCV64
