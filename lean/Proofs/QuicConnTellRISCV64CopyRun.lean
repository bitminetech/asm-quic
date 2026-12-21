import Proofs.QuicConnTellMoved
import Proofs.QuicConnTellRISCV64CopyEntry

noncomputable section
namespace Quic.ConnTell.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.ConnTell.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {r : Move} {d : Nat}
variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.Copy.RISCV64 (EntryInput LoopInput setPCs advanceRegister ReadGrant Reachable needsTransfer nextInput enterTail)
open Quic.RISCV64.WordRAM (patchWord)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)

variable {q : LoopInput} {mode : Bool} {v : Address} {w : Nat}

open Quic.Copy.RISCV64 (Snapshot RegistersPreserved registered callEvents traceAt registeredAccess)

theorem copy_resident (e : Loaded load a) (k : AtCopy a r d s)
    (snap : Snapshot (copyInput a r d s).call (copyInput a r d s).map a.physical t)
    (regs : RegistersPreserved s t) : ResidentFrame a.footprint s t := by
  have away (i : Nat) (hi : i < ((copyInput a r d s).call.remaining (copyInput a r d s).map).toNat) :
      ¬ a.footprint (a.physical (address (payload a r d).dst i)).toNat := by
    rw [copyLength e k] at hi
    have ok := (copy_dest e k hi).1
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
    by_cases dis : ∀ i, i < ((copyInput a r d s).call.remaining (copyInput a r d s).map).toNat →
        idx ≠ (a.physical (address (payload a r d).dst i)).toNat
    · rw [snap.2 idx dis];exact prior
    · apply Classical.byContradiction
      intro lost
      apply dis
      intro i hi eq
      apply lost
      rw [eq]
      have hit := snap.1 i hi
      change (t.mem[(Quic.Copy.RISCV64.destinationAt (copyInput a r d s).call.dst a.physical i).toNat]?).isSome = true
      rw [hit];rfl

structure CopyDone (a : Invocation) (r : Move) (d : Nat) (s t : RAMMachine) : Prop where
  witness : copyWitness r.key a s t (copyEvents a r d)
  bound : (copyEvents a r d).length ≤ 7 * (d) + 9
  memory : Moved r d (bytes a s) (bytes a t)
  frame : ResidentFrame a.footprint s t
  regs : RegistersPreserved s t

theorem copy_view (a : Invocation) (s : RAMMachine) (v : Address) :
    bytes a s v.toNat = UInt8.ofBitVec (Quic.Copy.RISCV64.view s a.physical v) := by
  rw [bytes,mappedBytesView,if_pos (BitVec.isLt _),BitVec.ofNat_toNat,BitVec.setWidth_eq]; rfl

theorem copy_exec (e : Loaded load a) (z : CopyImage a) (k : AtCopy a r d s) : ∃ t, CopyDone a r d s t := by
  let arg := copyInput a r d s
  let l := (a.calls (copySite .linuxRV r.key))
  have ready := copy_entry e z k
  obtain ⟨t,exec,length,pc,_,snap,regs⟩ := Quic.Copy.RISCV64.callObserved arg.call arg.map a.physical
    (continuation l) ready.ready ready.targetEven ready.loan ready.placement
  have resident := copy_resident e k snap regs
  have pub : registered.key l arg = payload a r d := copy_key e k
  let raw := callEvents arg.call arg.map
  have run : registered.run l arg (registered.trace (registered.key l arg)) ⟨t,a.physical⟩ :=
    ⟨rfl,rfl,exec⟩
  have eq : Equal (Copy.Registered.requirements registered) := Quic.Copy.RISCV64.linux_equal
  have output : Copy.Registered.CopyResult registered := eq.referenceOutput
  have footprint : Copy.Registered.TraceFootprint registered := eq.memoryBounds
  have effect := output l arg _ ready run
  have scope := footprint l arg ready
  dsimp only at effect scope
  rw [pub] at effect scope run
  have mem : Moved r d (bytes a s) (bytes a t) :=
    moved (copy_view a s) (copy_view a t) effect
  have trace : copyEvents a r d = raw.map registeredAccess := by
    change registered.trace (payload a r d) = _
    rw [← pub];rfl
  have pcs : ∀ ev ∈ copyEvents a r d, (Region.mk (a.b.child .copy) (Copy.Registered.imageSize .linuxRV)).Contains ev.pc :=
    fun ev hit => (scope ev hit).1
  rw [trace] at pcs
  have early := copyEarly raw registeredAccess e.geometry e.incoming.1 e.located e.link z.apart pcs
  refine ⟨t,⟨⟨raw,⟨exec,early,pc⟩,trace,arg,rfl,rfl,ready,run⟩,?_,mem,resident,regs⟩⟩
  rw [trace,List.length_map]
  rw [← copyLength e k]; exact length

theorem AtCopy.run (k : AtCopy a r d s) (e : Loaded load a) (image : CopyImage a)
    (rest : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b (copyChildren a rest)
      [.nested .copy (.inl (copyEvents a r d))] s t ∧ CopyDone a r d s t := by
  obtain ⟨t,done⟩ := copy_exec e image k
  have replay : copyRun a s t := by
    obtain ⟨raw,exec,_⟩ := done.witness
    exact ⟨r.key,raw,exec⟩
  exact ⟨t,.call .copy (copyPresent _) k.pc replay ⟨r.key,done.witness⟩
    (fun _ other => copyUnique replay other),done⟩

end Quic.ConnTell.RISCV64
