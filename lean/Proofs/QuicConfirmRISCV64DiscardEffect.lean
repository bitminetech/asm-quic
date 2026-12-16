import Proofs.QuicConfirmRISCV64DiscardResume
import Proofs.QuicDiscardSpaceSupply

noncomputable section
namespace Quic.Confirm.Machine.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.Confirm.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false


variable {a : Invocation} {l : Load .linuxRV} {d : Children l} {s t : RAMMachine}

open Quic.DiscardSpace (Same)
open Quic.DiscardSpace.Registered (Loan Handoff AfterDiscard topology)
open Quic.DropSpaceRecords (ring)

variable {p : DiscardPlacement d} {c : Nat} {u : Bytes}

def discardRequest (a : Invocation) (s : RAMMachine) :=
  fun i : Nat => (bytes a s) (((buffers a).arg .linuxRV).toNat + i)

structure DiscardEffect (a : Invocation) (p : DiscardPlacement d)
    (loan : Loan (arena a a.initial) (buffers a).extent ⟨c,1⟩)
    (s : RAMMachine) (log : DiscardSpace.Machine.RISCV64.History) (t : RAMMachine) : Prop where
  back : Control a t
  pc : AtSite a t (resumeOffset .discard)
  run : DiscardRun a p s log t
  unique : ∀ v, discardRaw a p s v → t = v
  limit : DiscardSpace.Machine.RISCV64.count log ≤ 5528 + 128 * (ring (arena a a.initial) ⟨c,1⟩).count
  reference : DiscardSpace.Result (buffers a).extent (arena a s) (discardRequest a s) (arena a t)
  returned : AfterDiscard loan (arena a t)
  partition : DiscardSpace.Registered.Partition loan (arena a t)
  trace : ∃ (i : ActualInput a d s)
    (z : DiscardSpace.Machine.RISCV64.Deployment (d.load .discard) (discardCall a d s i)),
      topology i.heap = topology loan.heap ∧
      DiscardSpace.Machine.RISCV64.Ready (d.load .discard) (discardCall a d s i) z ∧
      DiscardSpace.Machine.RISCV64.Completed (discardCall a d s i) z log t

theorem DiscardArgs.effect (h : DiscardArgs a s) (e : Loaded l a)
    (env : DiscardEnv a p) (loan : Loan (arena a a.initial) (buffers a).extent ⟨c,1⟩)
    (stage : Handoff loan.toNode u) (view : View (buffers a) (arena a s) u)
    (request : Same 16 (discardRequest a s) (Confirm.handshake c)) :
    ∃ log t, DiscardEffect a p loan s log t := by
  have layout := h.layout e d
  have before : DiscardSpace.Registered.stateBytes (bytes a s) (actual a d s) = arena a s := by rw [layout]; rfl
  have raw : DiscardSpace.Registered.requestBytes (bytes a s) (actual a d s) = discardRequest a s := by rw [layout]; rfl
  obtain ⟨i,heap,cost,transfer⟩ :=
    DiscardSpace.Registered.supply (mem := (bytes a s)) loan stage (actual a d s) rfl
      (by rw [before];exact view) (by rw [raw];exact request)
  obtain ⟨z,log,t,ready,done,run,unique⟩ := h.run e env i
  obtain ⟨back,pc⟩ := h.resume e done.abi
  have outcome : DiscardSpace.Registered.Outcome i
      (DiscardSpace.Registered.requestBytes (bytes a s) (actual a d s)) (DiscardSpace.Registered.stateBytes (bytes a t) (actual a d s)) :=
    done.result
  have after : DiscardSpace.Registered.stateBytes (bytes a t) (actual a d s) = arena a t := by rw [layout];rfl
  refine ⟨log,t,back,pc,run,unique,Nat.le_trans done.limit (Nat.le_of_eq (cost .linuxRV)),?_,?_,?_,
    i,z,heap,ready,done⟩
  · have result : DiscardSpace.Result (buffers a).extent
        (DiscardSpace.Registered.stateBytes (bytes a s) (actual a d s)) (DiscardSpace.Registered.requestBytes (bytes a s) (actual a d s))
        (DiscardSpace.Registered.stateBytes (bytes a t) (actual a d s)) := outcome.1
    rw [before,raw,after] at result
    exact result
  · rw [← after]
    exact (transfer _ ⟨outcome.1,done.partition⟩).1
  · rw [← after]
    exact (transfer _ ⟨outcome.1,done.partition⟩).2

end Quic.Confirm.Machine.RISCV64
