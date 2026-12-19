import Proofs.QuicTPWriteRISCV64Finish

noncomputable section
namespace Quic.TPWrite.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Baseline (Region)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load)
open Quic.TPWrite.Registered
open Quic.TPInt.RISCV64.RegisteredTarget (body width writer)
open EthLib.Networking.Quic (Varint)

set_option maxHeartbeats 3000000
set_option maxRecDepth 20000

variable {l : Load .linuxRV} {a : Invocation} {s t : RAMMachine}
    {k : Fin 6} {key v : Varint}

open Quic.TPInt.RISCV64

theorem Prepared.grant (h : Prepared a k key v s) (e : Loaded l a) (z : Environment a)
    {st mode} {f : Fin 3 → StagePlan}
    (w : WidthGrant (savedState a s 13) (a.b.child .integer) (setupData a.b key v)
      (widthContext a (widthStart a s key v) st mode))
    (r : Chain a key v (planFor a k s key v (widthContext a (widthStart a s key v) st mode) f)) :
    CallGrant s (a.b.child .integer) (planFor a k s key v
      (widthContext a (widthStart a s key v) st mode) f) := by
  let p := planFor a k s key v (widthContext a (widthStart a s key v) st mode) f
  have data (i : Fin 3) : (p.stage i).data = operands a (stageValue key v i)
      (cursor a.b (stageOffset p i)) := (r i).data
  have value (i : Fin 3) : (p.stage i).data.value = stageValue key v i :=
    congrArg WriterSetupData.value (data i)
  have cur (i : Fin 3) : (p.stage i).data.cursor = cursor a.b (stageOffset p i) :=
    congrArg WriterSetupData.cursor (data i)
  have slot8 (d : Nat) (fit : d+8 ≤ 64) (al : d%8 = 0) :=
    (e.localField fit al).aligned
  change CallGrant s _ p
  refine ⟨smallWord_valid key,smallWord_valid v,h.arg,h.value,h.cap,h.out,
    slot8 0 (by decide) (by decide),slot8 8 (by decide) (by decide),
    slot8 16 (by decide) (by decide),slot8 32 (by decide) (by decide),
    e.geometry.child_aligned,h.savedAt,h.prologue e z,?_,h.setup e z,
    (h.preparingFrame e 6).nestedFetch e z 0,w,?_,fun i => (r i).grant,
    fun i => congrArg WriterSetupData.sp (data i),r.frame e z rfl,value 0,value 1,value 2,
    cur 0,?_,?_,e.childBase.symm,rfl,rfl,rfl,rfl,h.savedLink,rfl,r.scratch e z rfl,rfl,?_⟩
  · intro i hi j hj
    exact ⟨8 * i+j,by omega,congrArg BitVec.toNat (e.slot_step (m := 8 * i) (by omega) (by omega) j hj)⟩
  · intro j hj
    exact ⟨136+j,by omega,congrArg BitVec.toNat (e.slot_step (m := 136) (by decide) (by decide) j hj)⟩
  · rw [cur,cur]
    exact (congrArg (cursor a.b) (Nat.zero_add _).symm).trans (cursor_step a.b 0 _)
  · rw [cur,cur]
    exact cursor_step _ _ _
  · intro live
    apply (r.done e z (h.widthResult e z w)).finish e z h
    intro j hj
    have atByte := live j hj
    rw [Nat.zero_add] at atByte
    exact atByte

end Quic.TPWrite.RISCV64
