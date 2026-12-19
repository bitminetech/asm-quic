import Proofs.QuicCryptoOutRISCV64Leases
import Proofs.QuicCryptoOutRISCV64AllocGrant
import Proofs.QuicCryptoOutWords

noncomputable section
namespace Quic.CryptoOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.CryptoOut.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.HeapAlloc.RISCV64 (KeepsRegs)
open Quic.TlsAppend (atOffset)
open Quic.HeapAlloc.Registered (offset_in)

abbrev tailGuest (a : Invocation) (s : RAMMachine) :=
  Quic.TlsAppend.RISCV64.afterPrefix a.calls.append (guest a s)

theorem tailRegs (a : Invocation) (s : RAMMachine) :
    KeepsRegs s (tailGuest a s).machine :=
  ((((((KeepsRegs.refl s).set _ _).set _ _).set _ _).set _ _).set _ _).set _ _

theorem tailResident (a : Invocation) (s : RAMMachine) :
    ResidentFrame (descriptorFootprint a) s (tailGuest a s).machine := by
  unfold tailGuest Quic.TlsAppend.RISCV64.afterPrefix Quic.TlsAppend.RISCV64.midway Quic.TlsAppend.RISCV64.advance
  dsimp only [guest]
  exact resident_trans (resident_trans (resident_trans (resident_trans (resident_trans (resident_put _ _ _ _ (by simp [ScratchRegister]))
    (resident_put _ _ _ _ (by simp [ScratchRegister])))
    (resident_put _ _ _ _ (by simp [ScratchRegister])))
    (resident_put _ _ _ _ (by simp [ScratchRegister])))
    (resident_put _ _ _ _ (by simp [ScratchRegister])))
    (resident_put _ _ _ _ (by simp [ScratchRegister]))

theorem restrictFootprint (h : ResidentFrame (descriptorFootprint a) s t) :
    ResidentFrame a.footprint s t :=
  ⟨h.regs,fun i hi => h.ram i (.inl hi),h.retains⟩

theorem CallFrame.tlsPlatform (f : CallFrame a s) (h : ResidentFrame (descriptorFootprint a) s t) :
    PlatformFrame a t := (f.trans (restrictFootprint h)).platform

theorem CallFrame.mode (e : Loaded load a) (f : CallFrame a s)
    (h : ControlsAgree s t) :
    ∃ mode, (translationMode .User).run t = .ok mode t := by
  have regs : ∀ r, ¬ platformReg r → a.initial.regs.get? r = t.regs.get? r :=
    fun r nr => (f.platform.regs r nr).trans (h r fun bad => nr (.inl (.inl bad)))
  obtain ⟨_,m,_,_,mode⟩ := e.translation t regs
  exact ⟨m,mode⟩

theorem tlsSource (a : Invocation) (v : Address) (hit : a.b.source.Contains v) :
    canRead a.b v 1 :=
  ⟨.inl rfl,Nat.mod_one _,.inr (.inl ⟨hit.1,hit.2⟩)⟩

theorem tlsRead (e : Loaded load a) (h : PlatformFrame a s) {v : Address} {w : Nat}
    (access : canRead a.b v w) :
    OrdinaryRead (mapping a s) s v w (.Load .Data) ∧
    (transform_effective_address (.Virtaddr v) (.Load .Data)).run s = .ok (.Virtaddr v) s := by
  obtain ⟨tr,rd,eff,_⟩ := e.reads s h v w access
  exact ⟨⟨⟨a.physical v,tr,rd⟩⟩,eff⟩

theorem tlsWrite (a : Invocation) (v : Address) (hit : a.b.arena.Contains v) :
    canWrite a.b v 1 :=
  ⟨.inl rfl,Nat.mod_one _,.inl ⟨hit.1,hit.2⟩⟩

theorem tlsInjective (e : Loaded load a) {v : Address} (hit : a.b.arena.Contains v)
    (q : Address) (eq : a.physical v = a.physical q) : v = q := by
  have zero : v + BitVec.ofNat 64 0 = v := BitVec.add_zero _
  exact zero.symm.trans (e.writeInjective v q 1 (tlsWrite a v hit) 0 (by decide) (by rw [zero,eq]))

theorem tlsUnprotected (e : Loaded load a) {v : Address} (hit : a.b.arena.Contains v) :
    ¬ descriptorFootprint a (a.physical v).toNat := by
  rintro (f | ⟨q,desc,eq⟩)
  · have h := e.writesApart v 1 (tlsWrite a v hit) 0 (by decide)
    rw [show v + BitVec.ofNat 64 0 = v from BitVec.add_zero _] at h
    exact h f
  · have same := tlsInjective e hit q (BitVec.eq_of_toNat_eq eq.symm)
    subst q
    exact e.geometry.stateApart (by simp) v hit
      (submem (Geometry.inStack e.geometry.descriptor.1) desc)

theorem tlsAlign (e : Loaded load a) : a.b.append.toNat % 4 = 0 :=
  e.aligned (a.b.appendCode .linuxRV) (by simp [Buffers.images])

theorem tlsOffset (k : Transfer a s) :
    Quic.TlsAppend.RISCV64.offsetAddress (guest a s) = a.b.descriptor .linuxRV + 8 := by
  change atOffset (Quic.TlsAppend.RISCV64.reg s .x12) 8 = _
  rw [k.descValue];rfl

theorem tlsOffsetProtected (e : Loaded load a) (k : Transfer a s) (i : Nat) (hi : i < 8) :
    descriptorFootprint a (a.physical (atOffset (Quic.TlsAppend.RISCV64.offsetAddress (guest a s)) i)).toNat := by
  rw [tlsOffset k]
  right
  refine ⟨_,?_,rfl⟩
  have d := e.geometry.descriptor.1
  have lim : 8 + i < 16 := by omega
  have h := offset_in (subvalid e.geometry.scratch d) (a := a.b.descriptor .linuxRV)
    (w := 16) ⟨Nat.le_refl _,Nat.le_refl _⟩ lim
  rw [BitVec.ofNat_add,←BitVec.add_assoc] at h
  exact h

end Quic.CryptoOut.RISCV64
