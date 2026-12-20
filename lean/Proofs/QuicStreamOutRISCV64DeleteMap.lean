import Proofs.QuicStreamOutRISCV64DeleteTrace

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {m : Bytes} {n : Nat}
open Quic.Put24.Contract (Profile)

open Quic.StreamFree.Registered (wordAt)


open Quic.Baseline (Region)
open Quic.RangesRemove.RISCV64 (callRAM physicalSpace)

def baseRAM (a : Invocation) := (a.physical (listBase a.b)).toNat

theorem virtualOffset (g : Geometry .linuxRV a.b) (i : Nat) (hi : i < 72) :
    (listBase a.b + BitVec.ofNat 64 i).toNat = (listBase a.b).toNat + i :=
  offset_nat (r := ⟨listBase a.b,72⟩) g.lossValid (d := i) (w := 1) hi (by decide)

theorem physicalOffset (z : RemoveImage a) (i : Nat) (hi : i < 72) :
    (a.physical (listBase a.b + BitVec.ofNat 64 i)).toNat = baseRAM a + i := by
  rw [listBase,z.linear i hi]
  exact offset_nat z.backing (w := 1) (d := i) hi (by decide)

theorem physicalHit (e : Loaded l a) (z : RemoveImage a) (v : Address)
    (i : Nat) (hi : i < 72) (mutableByte : i = 0 ∨ 8 ≤ i) :
    (a.physical v).toNat = baseRAM a + i ↔ v.toNat = (listBase a.b).toNat + i := by
  have g := e.geometry
  let atI := listBase a.b + BitVec.ofNat 64 i
  have eq : atI.toNat = (listBase a.b).toNat + i := virtualOffset g i hi
  have aw : canWrite a.b atI 1 := by
    refine ⟨.inl rfl,by omega,?_⟩
    rcases mutableByte with rfl|lo
    · simpa [atI] using Geometry.countWrite .linuxRV a.b
    · refine .inl ⟨lossSlots a.b,by simp [lossSlots,Buffers.changed],?_⟩
      have start : (a.b.stream+136).toNat = a.b.stream.toNat+136 :=
        g.streamWordNat (i := 136) (by decide)
      have base : (listBase a.b).toNat = a.b.stream.toNat+128 :=
        g.streamWordNat (i := 128) (by decide)
      change (a.b.stream+136).toNat ≤ atI.toNat ∧ atI.toNat+1 ≤ (a.b.stream+136).toNat+64
      omega
  rw [← physicalOffset z i hi,← eq]
  constructor
  · intro hit
    have same : a.physical atI = a.physical v := BitVec.eq_of_toNat_eq hit.symm
    have inj := e.writeInjective atI v 1 aw 0 (by decide) (by simpa using same)
    have equal : atI = v := by simpa using inj
    exact congrArg BitVec.toNat equal.symm
  · intro hit
    have equal : v = atI := BitVec.eq_of_toNat_eq hit
    rw [equal]

theorem physicalSpan (e : Loaded l a) (z : RemoveImage a) (v : Address) (count : Nat)
    (fit : count ≤ 4) :
    (baseRAM a+8 ≤ (a.physical v).toNat ∧ (a.physical v).toNat < baseRAM a+8+16*(count-1)) ↔
    ((listBase a.b).toNat+8 ≤ v.toNat ∧ v.toNat < (listBase a.b).toNat+8+16*(count-1)) := by
  constructor
  · intro h
    have := (physicalHit e z v ((a.physical v).toNat - baseRAM a) (by omega) (.inr (by omega))).mp (by omega)
    omega
  · intro h
    have := (physicalHit e z v (v.toNat - (listBase a.b).toNat) (by omega) (.inr (by omega))).mpr (by omega)
    omega

theorem physicalRead (e : Loaded l a) (z : RemoveImage a) (s : RAMMachine)
    (i : Nat) (hi : i < 72) :
    RangesRemove.RISCV64.bytes s (baseRAM a + i) = bytes a s ((listBase a.b).toNat + i) := by
  rw [← physicalOffset z i hi,← virtualOffset e.geometry i hi,rvByte]
  rfl

end Quic.StreamOut.RISCV64
