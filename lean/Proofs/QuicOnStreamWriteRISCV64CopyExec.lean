import Proofs.QuicOnStreamWriteRISCV64CopyEntry
import Proofs.QuicOnStreamWriteCopyMemory

noncomputable section
namespace Quic.OnStreamWrite.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnStreamWrite.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 750000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.Copy.RISCV64 (EntryInput LoopInput setPCs advanceRegister ReadGrant Reachable needsTransfer nextInput enterTail)
open Quic.RISCV64.WordRAM (patchWord)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)

variable {q : LoopInput} {mode : Bool} {v : Address} {w : Nat}

open Quic.Copy.RISCV64 (Snapshot RegistersPreserved registered callEvents traceAt registeredAccess)

theorem copy_resident (e : Loaded load a) (k : CopyReady a s) (room : Space a.x)
    (more : 0 < a.x.count)
    (snap : Snapshot (copyInput a s).call (copyInput a s).map a.physical t)
    (regs : RegistersPreserved s t) : ResidentFrame a.footprint s t := by
  have away (i : Nat) (hi : i < ((copyInput a s).call.remaining (copyInput a s).map).toNat) :
      ¬ a.footprint (a.physical (address (payload a).dst i)).toNat := by
    rw [copy_length e k] at hi
    have ok := (copy_dest e room more hi).1
    have out := e.writesApart _ _ ok 0 (by decide)
    simpa using out
  refine ⟨?_,?_,?_⟩
  · intro r h
    apply Eq.symm
    apply regs r
    unfold Quic.Copy.RISCV64.CopyScratch ScratchRegister at *
    rintro (rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl) <;> exact h (by simp)
  · intro idx hit
    apply Eq.symm
    apply snap.2
    intro i hi eq
    exact away i hi (eq ▸ hit)
  · intro idx prior
    by_cases dis : ∀ i, i < ((copyInput a s).call.remaining (copyInput a s).map).toNat →
        idx ≠ (a.physical (address (payload a).dst i)).toNat
    · rw [snap.2 idx dis];exact prior
    · apply Classical.byContradiction
      intro lost
      apply dis
      intro i hi eq
      apply lost
      rw [eq]
      have hit := snap.1 i hi
      change (t.mem[(Quic.Copy.RISCV64.destinationAt (copyInput a s).call.dst a.physical i).toNat]?).isSome = true
      rw [hit];rfl

def copyEvents (a : Invocation) := traceAt (payload a)

structure CopyDone (a : Invocation) (s t : RAMMachine) : Prop where
  witness : copyWitness a s t (copyEvents a)
  bound : (copyEvents a).length ≤ 7 * a.x.count + 9
  memory : Moved a.b a.x (bytes a s) (bytes a t)
  frame : ResidentFrame a.footprint s t

theorem copy_view (a : Invocation) (s : RAMMachine) (v : Address) :
    bytes a s v.toNat = UInt8.ofBitVec (Quic.Copy.RISCV64.view s a.physical v) := by
  rw [bytes,mappedBytesView,if_pos (BitVec.isLt _),BitVec.ofNat_toNat,BitVec.setWidth_eq]; rfl

theorem copy_exec (e : Loaded load a) (k : CopyReady a s) (room : Space a.x)
    (more : 0 < a.x.count) : ∃ t, CopyDone a s t := by
  let d := copyInput a s
  let l := a.calls.copy
  have ready := copy_entry e k room more
  obtain ⟨t,exec,length,pc,_,snap,regs⟩ := Quic.Copy.RISCV64.callObserved d.call d.map a.physical
    (continuation l) ready.ready ready.targetEven ready.loan ready.placement
  have resident := copy_resident e k room more snap regs
  have pub : registered.key l d = payload a := copy_key e k
  let raw := callEvents d.call d.map
  have run : registered.run l d (registered.trace (registered.key l d)) ⟨t,a.physical⟩ :=
    ⟨rfl,rfl,exec⟩
  have eq : Equal (Copy.Registered.requirements registered) := coverage_checked.2.2.1
  have output : Copy.Registered.CopyResult registered := eq.referenceOutput
  have footprint : Copy.Registered.TraceFootprint registered := eq.memoryBounds
  have effect := output l d _ ready run
  have scope := footprint l d ready
  dsimp only at effect scope
  rw [pub] at effect scope run
  have mem : Moved a.b a.x (bytes a s) (bytes a t) :=
    moved .linuxRV (copy_view a s) (copy_view a t) effect
  have trace : copyEvents a = raw.map registeredAccess := by
    change registered.trace (payload a) = _
    rw [← pub];rfl
  have pcs : ∀ ev ∈ copyEvents a, (Region.mk a.b.copy (Copy.Registered.imageSize .linuxRV)).Contains ev.pc :=
    fun ev hit => (scope ev hit).1
  rw [trace] at pcs
  have early := copy_early raw registeredAccess e.geometry pcs _ (copy_ret e)
  refine ⟨t,⟨⟨raw,⟨exec,early,pc⟩,trace,d,rfl,rfl,ready,run⟩,?_,mem,resident⟩⟩
  rw [trace,List.length_map]
  rw [← copy_length e k]; exact length

end Quic.OnStreamWrite.RISCV64
