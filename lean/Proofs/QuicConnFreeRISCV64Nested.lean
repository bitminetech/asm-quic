import Proofs.QuicConnFreeLift
import Proofs.QuicConnFreeRISCV64HeapRoom
import Proofs.QuicConnFreeRISCV64Replay
import Proofs.QuicConnFreeRISCV64Away

namespace Quic.ConnFree.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.ConnFree.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event inside)

set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

variable {load : Load .linuxRV} {a : Invocation} {child : Quic.StreamFree.RISCV64.Invocation}

theorem includes (p : Buffers)  (g : Geometry .linuxRV p) :
    Includes .linuxRV p (streamArgs p) := by
  have sz := sizes p
  have arg : outputCell p = p.stackBase .linuxRV + BitVec.ofNat 64 264 := by
    unfold outputCell frameBase Buffers.stackBase
    rw [sz.stack]
    bv_omega
  have length : StreamFree.Registered.stackWritable .linuxRV = 144 := by rfl
  have eq : (streamArgs p).stackBase .linuxRV = p.stackBase .linuxRV := by
    unfold StreamFree.Registered.Buffers.stackBase Buffers.stackBase
    rw [length, sz.stack]
    change p.sp - 144 - 144 = p.sp - 288
    bv_omega
  refine ⟨rfl, by intro j; cases j <;> rfl, ?_, ?_, ?_⟩
  · change inside _ (outputCell p) 8
    rw [arg]
    exact g.frameRead (by rw [sz.stack, sz.caller]; decide) (by decide)
  · rw [eq, length]
    exact ⟨Nat.le_refl _, Nat.add_le_add_left (by
      change 144 + _ ≤ stackWritable .linuxRV + _
      rw [sz.stack]
      omega) _⟩
  · rw [eq, length]
    exact ⟨Nat.le_refl _, Nat.add_le_add_left (by
      change 144 ≤ stackWritable .linuxRV
      rw [sz.stack]
      decide) _⟩

theorem child_instruction (j : StreamFree.Registered.Part) (base : Address) (s : RAMMachine)
    (event : Event) (t : RAMMachine) (step : Quic.StreamFree.RISCV64.engine.instruction j base s event t) :
    engine.instruction (embed j) base s event t := by
  cases j <;> exact step

structure Attached (a : Invocation) (child : Quic.StreamFree.RISCV64.Invocation) : Prop where
  buffersEq : Quic.StreamFree.RISCV64.buffers child = streamArgs (buffers a)
  extent : child.extent = a.extent
  calls : child.calls = a.calls.nested
  physical : child.physical = a.physical
  footprint : child.footprint = a.footprint
  loaded : Quic.StreamFree.RISCV64.Loaded a.calls.stream child

theorem Attached.entry (b : Attached a child) : check a .stream child.initial := by
  intro _
  exact ⟨child, rfl, b.extent, b.calls, b.physical, b.footprint, b.loaded⟩

theorem Attached.inner (b : Attached a child) (j : StreamFree.Registered.Part) (s : RAMMachine)
    (safe : Quic.StreamFree.RISCV64.check child j s) (other : j ≠ .wrapper) : check a (embed j) s := by
  cases j with
  | wrapper => exact False.elim (other rfl)
  | heap =>
    intro pc
    obtain ⟨r, init, size, r1, r2, grant⟩ := safe (by rw [b.calls]; exact pc)
    rw [b.calls] at grant
    exact ⟨r, init, size.trans b.extent, r1.trans b.physical, r2.trans b.footprint, .inr grant⟩
  | conn =>
    intro pc
    have address : child.calls.conn.actualEntry = a.calls.nested.conn.actualEntry := by
      rw [b.calls]
    obtain ⟨r, init, map, output, grant⟩ := safe (by rw [address]; exact pc)
    rw [b.calls] at grant
    unfold Quic.StreamFree.RISCV64.mapping at map
    rw [b.physical] at map
    unfold Quic.StreamFree.RISCV64.lookupOutput at output
    rw [b.physical, b.buffersEq] at output
    exact ⟨r, init, map, output, grant⟩
  | index =>
    intro pc
    have address : child.calls.index.actualEntry = a.calls.nested.index.actualEntry := by
      rw [b.calls]
    obtain ⟨r, init, map, output, grant⟩ := safe (by rw [address]; exact pc)
    rw [b.calls] at grant
    unfold Quic.StreamFree.RISCV64.mapping at map
    rw [b.physical] at map
    unfold Quic.StreamFree.RISCV64.lookupOutput at output
    rw [b.physical, b.buffersEq] at output
    exact ⟨r, init, map, output, grant⟩
  | slot =>
    intro pc
    have address : child.calls.slot.actualEntry = a.calls.slot.actualEntry := by
      rw [b.calls]
      rw [← b.calls]
      have mapped := congrArg StreamFree.Registered.Buffers.slotEntry b.buffersEq
      exact mapped
    obtain ⟨r, init, map, output, grant⟩ := safe (by rw [address]; exact pc)
    rw [b.calls] at grant
    unfold Quic.StreamFree.RISCV64.mapping at map
    rw [b.physical] at map
    unfold Quic.StreamFree.RISCV64.lookupOutput at output
    rw [b.physical, b.buffersEq] at output
    exact ⟨r, init, map, Or.inr ⟨output, grant⟩⟩

theorem Attached.path (b : Attached a child) (e : Loaded load a)
    (head : child.input.layout.prior = []) {t : RAMMachine}
    (run : Quic.StreamFree.RISCV64.Runs child
      ((StreamFree.Registered.operations (StreamFree.Registered.publicKey child.input)).flatMap
        (Quic.StreamFree.RISCV64.trace (StreamFree.Registered.publicKey child.input))) child.initial t) :
    Path engine .linuxRV (buffers a) (check a)
      ((StreamFree.Registered.operations (StreamFree.Registered.publicKey child.input)).flatMap
        (Quic.StreamFree.RISCV64.trace (StreamFree.Registered.publicKey child.input))) child.initial t := by
  have nested : Includes .linuxRV (buffers a) (Quic.StreamFree.RISCV64.buffers child) := by
    rw [b.buffersEq]
    exact includes _ e.geometry
  have diff : Gap (Quic.StreamFree.RISCV64.buffers child) :=
    gap b.loaded.link b.loaded.incoming.1 (congrArg (·.actualEntry) b.loaded.caller) rfl rfl rfl rfl
  have avoid := Quic.StreamFree.RISCV64.head_away (StreamFree.Registered.publicKey child.input)
    b.loaded.geometry (Quic.StreamFree.RISCV64.sizes _)
    (Quic.StreamFree.RISCV64.stackMod b.loaded) diff head
  refine liftPath nested child_instruction (fun _ => rfl) b.inner ?_ run avoid b.entry
  intro s ne pc
  have entry : (Quic.StreamFree.RISCV64.buffers child).entry = a.calls.stream.actualEntry :=
    congrArg (·.actualEntry) b.loaded.caller
  exfalso
  apply ne
  rw [entry]
  exact pc

end Quic.ConnFree.RISCV64
