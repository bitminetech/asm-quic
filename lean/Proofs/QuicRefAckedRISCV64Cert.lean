import Expected.QuicRefAckedRISCV64FindRun
import Proofs.QuicRefAckedRISCV64Code
import Proofs.QuicRefAckedGeometry

noncomputable section
namespace Quic.RefAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}




variable {d : Children l}

theorem findCall_eq (e : Loaded l a) (d : Children l) (s : RAMMachine) :
    findCall a s = lookupCall a (d.load .find) s := by
  unfold findCall lookupCall
  rw [destination (bound_calls e d),continuation_eq (bound_calls e d)]

theorem FindStart.layout (h : FindStart a s) (e : Loaded l a) :
    let x := RefStream.RISCV64.inputFrom (findCall a s) (mapping a s)
    ∃ layout : RefStream.Layout (buffers a).state x.refOffset x.table x.count,
      layout.stateSize = (buffers a).extent := by
  intro x
  have eq : Corresponds x a.input.key := h.matchesKey e
  rw [eq.offset,eq.table,eq.count]
  exact ⟨a.input.layout,a.input.extent⟩

theorem initial_align (e : Loaded l a) :
    (buffers a).sp.toNat % 16 = 0 := by
  exact e.stackAligned

theorem FindStart.arg_align (h : FindStart a s) (e : Loaded l a) :
    (findCall a s).output.toNat % 8 = 0 := by
  exact e.geometry.arg_align (initial_align e)

theorem FindStart.lease (h : FindStart a s) (e : Loaded l a) (d : Children l)
    (v : Address) (n : Nat) (width : n = 1 ∨ n = 2 ∨ n = 4 ∨ n = 8)
    (aligned : v.toNat % n = 0)
    (scope : inside (buffers a).ram v n ∨ inside (buffers a).input v n) :
    RefStream.RISCV64.ReadLease (mapping a s) s (findScope (buffers a) (d.load .find)) v n := by
  obtain ⟨trans,rd,tr,_⟩ := e.loads s h.fixed v n
    ⟨width,aligned,scope.imp_right Or.inl⟩
  exact ⟨Or.inl ⟨rfl,scope⟩,⟨a.physical v,trans,rd⟩,tr,aligned⟩

end Quic.RefAcked.RISCV64
