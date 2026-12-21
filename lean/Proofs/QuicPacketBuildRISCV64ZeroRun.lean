import Proofs.QuicPacketBuildRISCV64ZeroEntry

noncomputable section
namespace Quic.PacketBuild.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.PacketBuild.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}


open Quic.Zero.RISCV64 (EntryInput LoopInput setPCs advanceRegister ReadGrant Reachable needsTransfer nextInput enterTail)
open Quic.RISCV64.WordRAM (patchWord)
open Quic.HeapAlloc.Registered (offset_in inside_offset offset_nat)

variable {q : LoopInput} {mode : Bool} {v : Address} {w : Nat}

open Quic.Zero.RISCV64 (Snapshot RegistersPreserved registered callEvents traceAt registeredAccess)

theorem zero_resident (e : Loaded load a) (k : AtZero a s)
    (snap : Snapshot (zeroInput a s).call (zeroInput a s).map a.physical t)
    (regs : RegistersPreserved s t) : ResidentFrame a.footprint s t := by
  have away (i : Nat) (hi : i < ((zeroInput a s).call.remaining (zeroInput a s).map).toNat) :
      ¬ a.footprint (a.physical (address (clearKey a).dst i)).toNat := by
    rw [zeroLength e k] at hi
    have ok := (zero_dest e k hi).1
    have out := e.writesApart _ _ ok 0 (by decide)
    simpa using out
  refine ⟨?_,?_,?_⟩
  · intro r h
    apply Eq.symm
    apply regs r
    unfold Quic.Zero.RISCV64.ZeroScratch ScratchRegister at *
    rintro (rfl|rfl|rfl|rfl|rfl) <;> exact h (by simp)
  · intro idx hit
    apply Eq.symm
    apply snap.2
    intro i hi eq
    exact away i hi (eq ▸ hit)
  · intro idx prior
    by_cases dis : ∀ i, i < ((zeroInput a s).call.remaining (zeroInput a s).map).toNat →
        idx ≠ (a.physical (address (clearKey a).dst i)).toNat
    · rw [snap.2 idx dis];exact prior
    · apply Classical.byContradiction
      intro lost
      apply dis
      intro i hi eq
      apply lost
      rw [eq]
      have hit := snap.1 i hi
      change (t.mem[(Quic.Zero.RISCV64.destinationAt (zeroInput a s).call.dst a.physical i).toNat]?).isSome = true
      rw [hit];rfl

structure ZeroDone (a : Invocation) (s t : RAMMachine) : Prop where
  witness : zeroWitness a s t (zeroEvents a)
  bound : (zeroEvents a).length ≤ 5 * 160 + 6
  memory : Zero.Zeroed (Quic.Zero.RISCV64.view s a.physical) (Quic.Zero.RISCV64.view t a.physical) a.b.packet 160
  frame : ResidentFrame a.footprint s t
  regs : RegistersPreserved s t

theorem zero_view (a : Invocation) (s : RAMMachine) (v : Address) :
    bytes a s v.toNat = UInt8.ofBitVec (Quic.Zero.RISCV64.view s a.physical v) := by
  rw [bytes,mappedBytesView,if_pos (BitVec.isLt _),BitVec.ofNat_toNat,BitVec.setWidth_eq]; rfl

theorem zero_exec (e : Loaded load a) (z : ZeroImage a) (k : AtZero a s) : ∃ t, ZeroDone a s t := by
  let arg := zeroInput a s
  let l := (a.calls (zeroSite .linuxRV))
  have ready := zero_entry e z k
  obtain ⟨t,exec,length,pc,_,snap,regs⟩ := Quic.Zero.RISCV64.callObserved arg.call arg.map a.physical
    (continuation l) ready.ready ready.targetEven ready.loan ready.placement
  have resident := zero_resident e k snap regs
  have pub : registered.key l arg = clearKey a := zero_key e k
  let raw := callEvents arg.call arg.map
  have run : registered.run l arg (registered.trace (registered.key l arg)) ⟨t,a.physical⟩ :=
    ⟨rfl,rfl,exec⟩
  have eq : Equal (Zero.Registered.requirements registered) := Quic.Zero.RISCV64.linux_equal
  have output : Zero.Registered.ZeroResult registered := eq.referenceOutput
  have footprint : Zero.Registered.TraceFootprint registered := eq.memoryBounds
  have effect := output l arg _ ready run
  have scope := footprint l arg ready
  dsimp only at effect scope
  rw [pub] at effect scope run
  have mem : Zero.Zeroed (Quic.Zero.RISCV64.view s a.physical) (Quic.Zero.RISCV64.view t a.physical) a.b.packet 160 :=
    effect
  have trace : zeroEvents a = raw.map registeredAccess := by
    change registered.trace (clearKey a) = _
    rw [← pub];rfl
  have pcs : ∀ ev ∈ zeroEvents a, (Region.mk (a.b.child .clear) (Zero.Registered.imageSize .linuxRV)).Contains ev.pc :=
    fun ev hit => (scope ev hit).1
  rw [trace] at pcs
  have early := zeroEarly raw registeredAccess e.geometry e.incoming.1 e.located e.link z.apart pcs
  refine ⟨t,⟨⟨raw,⟨exec,early,pc⟩,trace,arg,rfl,rfl,ready,run⟩,?_,mem,resident,regs⟩⟩
  rw [trace,List.length_map]
  rw [← zeroLength e k]; exact length

theorem AtZero.run (k : AtZero a s) (e : Loaded load a) (image : ZeroImage a)
    (rest : Children RAMMachine) :
    ∃ t, Route engine .linuxRV a.b (zeroChildren a rest)
      [.nested .clear (.inl (zeroEvents a))] s t ∧ ZeroDone a s t := by
  obtain ⟨t,done⟩ := zero_exec e image k
  have replay : zeroRun a s t := by
    obtain ⟨raw,exec,_⟩ := done.witness
    exact ⟨raw,exec⟩
  exact ⟨t,.call .clear (zeroPresent _) k.pc replay done.witness
    (fun _ other => zeroUnique replay other),done⟩

end Quic.PacketBuild.RISCV64
