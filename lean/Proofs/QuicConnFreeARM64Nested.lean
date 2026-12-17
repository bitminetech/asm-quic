import Proofs.QuicConnFreeLift
import Proofs.QuicConnFreeARM64HeapRoom
import Proofs.QuicConnFreeARM64Replay
import Proofs.QuicConnFreeARM64Away

namespace Quic.ConnFree.ARM64

open Arm64
open Quic.Baseline
open Quic.ConnFree.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event inside)

set_option maxHeartbeats 2000000
set_option maxRecDepth 24000

variable {os : OS} {load : Load os.profile} {a : Invocation os} {child : Quic.StreamFree.ARM64.Invocation os}

theorem includes (p : Buffers) (os : OS)  (g : Geometry os.profile p) :
    Includes os.profile p (streamArgs p) := by
  have sz := sizes os p
  have arg : outputCell p = p.stackBase os.profile + BitVec.ofNat 64 232 := by
    unfold outputCell frameBase Buffers.stackBase
    rw [sz.stack]
    bv_omega
  have length : StreamFree.Registered.stackWritable os.profile = 128 := by cases os <;> rfl
  have eq : (streamArgs p).stackBase os.profile = p.stackBase os.profile := by
    unfold StreamFree.Registered.Buffers.stackBase Buffers.stackBase
    rw [length, sz.stack]
    change p.sp - 128 - 128 = p.sp - 256
    bv_omega
  refine ⟨rfl, by intro j; cases j <;> rfl, ?_, ?_, ?_⟩
  · change inside _ (outputCell p) 8
    rw [arg]
    exact g.frameRead (by rw [sz.stack, sz.caller]; decide) (by decide)
  · rw [eq, length]
    exact ⟨Nat.le_refl _, Nat.add_le_add_left (by
      change 128 + _ ≤ stackWritable os.profile + _
      rw [sz.stack]
      omega) _⟩
  · rw [eq, length]
    exact ⟨Nat.le_refl _, Nat.add_le_add_left (by
      change 128 ≤ stackWritable os.profile
      rw [sz.stack]
      decide) _⟩

theorem child_instruction (j : StreamFree.Registered.Part) (base : Address) (s : State)
    (event : Event) (t : State) (step : Quic.StreamFree.ARM64.engine.instruction j base s event t) :
    engine.instruction (embed j) base s event t := by
  cases j <;> exact step

structure Attached (a : Invocation os) (child : Quic.StreamFree.ARM64.Invocation os) : Prop where
  buffersEq : Quic.StreamFree.ARM64.buffers child = streamArgs (buffers a)
  extent : child.extent = a.extent
  calls : child.calls = a.calls.nested
  loaded : Quic.StreamFree.ARM64.Loaded a.calls.stream child

theorem Attached.entry (b : Attached a child) : check a .stream child.initial := by
  intro _
  exact ⟨child, rfl, b.extent, b.calls, b.loaded⟩

theorem Attached.inner (b : Attached a child) (j : StreamFree.Registered.Part) (s : State)
    (safe : Quic.StreamFree.ARM64.check child j s) (other : j ≠ .wrapper) : check a (embed j) s := by
  cases j with
  | wrapper => exact False.elim (other rfl)
  | heap =>
    intro pc
    obtain ⟨r, init, size, grant⟩ := safe (by rw [b.calls]; exact pc)
    rw [b.calls] at grant
    exact ⟨r, init, size.trans b.extent, .inr grant⟩
  | conn =>
    intro pc
    have ok := safe (by rw [b.calls]; exact pc)

    cases os <;> simp only [Quic.StreamFree.ARM64.connEntry, connEntry, b.calls] at ok ⊢ <;> exact ok
  | index =>
    intro pc
    have ok := safe (by rw [b.calls]; exact pc)

    cases os <;> simp only [Quic.StreamFree.ARM64.indexEntry, indexEntry, b.calls] at ok ⊢ <;> exact ok
  | slot =>
    intro pc
    have ok := safe (by rw [show child.calls.slot.actualEntry = a.calls.slot.actualEntry from congrArg StreamFree.Registered.Buffers.slotEntry b.buffersEq]; exact pc)
    right
    cases os <;> simp only [Quic.StreamFree.ARM64.slotEntry, innerSlotEntry, b.calls] at ok ⊢ <;> exact ok

theorem Attached.path (b : Attached a child) (e : Loaded load a)
    (head : child.input.layout.prior = []) {t : State}
    (run : Quic.StreamFree.ARM64.Runs child
      ((StreamFree.Registered.operations (StreamFree.Registered.publicKey child.input)).flatMap
        (Quic.StreamFree.ARM64.trace (StreamFree.Registered.publicKey child.input))) child.initial t) :
    Path engine os.profile (buffers a) (check a)
      ((StreamFree.Registered.operations (StreamFree.Registered.publicKey child.input)).flatMap
        (Quic.StreamFree.ARM64.trace (StreamFree.Registered.publicKey child.input))) child.initial t := by
  have nested : Includes os.profile (buffers a) (Quic.StreamFree.ARM64.buffers child) := by
    rw [b.buffersEq]
    exact includes _ os e.geometry
  have diff : Gap (Quic.StreamFree.ARM64.buffers child) :=
    gap b.loaded.link b.loaded.incoming.1 (congrArg (·.actualEntry) b.loaded.caller) rfl rfl rfl rfl
  have avoid := Quic.StreamFree.ARM64.head_away (StreamFree.Registered.publicKey child.input)
    b.loaded.geometry (Quic.StreamFree.ARM64.sizes os _)
    (Quic.StreamFree.ARM64.stackMod b.loaded) diff head
  refine liftPath nested child_instruction (fun _ => rfl) b.inner ?_ run avoid b.entry
  intro s ne pc
  have entry : (Quic.StreamFree.ARM64.buffers child).entry = a.calls.stream.actualEntry :=
    congrArg (·.actualEntry) b.loaded.caller
  exfalso
  apply ne
  rw [entry]
  exact congrArg some pc

end Quic.ConnFree.ARM64
