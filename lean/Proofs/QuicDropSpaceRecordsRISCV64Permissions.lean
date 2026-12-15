import Expected.QuicDropSpaceRecordsRISCV64Platform
import Proofs.QuicDropSpaceRecordsRISCV64Config
import Proofs.QuicDropSpaceRecordsRISCV64LeafPaths

noncomputable section
namespace Quic.DropSpaceRecords.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Vget (TraceEvent relativeAddress)
open Quic.Put24.Contract (Load)
open Registered (Public Input Loan Buffers Loaded Valid Mirrors Fits)
set_option maxRecDepth 50000
set_option maxHeartbeats 3200000
set_option linter.unusedSimpArgs false

open Quic.CloseTimer.RISCV64 (wordRegs)
variable {g : Guest} {m t : RAMMachine}

open Registered (w wn offset conn position)
variable {d : Bytes} {i : Nat}

open Quic.Baseline (Region)
open Registered (fits separate)

def stack (g : Guest) : Region := ⟨g.fp,128⟩

theorem Grants.vs (h : Grants g) : (stack g).Valid := h.stackBound

theorem Grants.fs (h : Grants g) {j : Nat} (hj : j+8 ≤ 128) : Fits (stack g) (slot g j) 8 :=
  fits h.vs (i := j) hj (by decide)

theorem Grants.inputFit (h : Grants g) : Fits g.a.b.ram (connection g.key) 2216 :=
  fits h.valid.ext (i := g.a.q.connection) (by have := h.valid.room;change _ ≤ g.a.b.extent;omega) (by decide)

theorem Grants.stackRead (h : Grants g) (j : Nat) (hj : j < 8) :
    g.lease.readable (slot g 112 + w j) := by
  refine (h.valid.reads g.layout.stack (by simp) _ ?_).1
  rw [h.valid.stack]
  exact (h.fs (j := 112) (by decide)).atByte h.vs j hj

theorem Grants.baseRead (h : Grants g) (j : Nat) (hj : j < 2216) :
    g.lease.readable (connection g.key + w j) := by
  refine (h.valid.reads g.layout.state (by simp) _ ?_).1
  rw [h.valid.state]
  exact h.inputFit.atByte h.valid.ext j hj

theorem Grants.differentSlots (h : Grants g) (i j : Nat) (hi : i < 8) (hj : j < 8) :
    slot g 120 + w i ≠ slot g 112 + w j := by
  change relativeAddress (relativeAddress g.fp 120) i ≠ relativeAddress (relativeAddress g.fp 112) j
  rw [along,along]
  intro eq
  exact h.stackNe (i := 120 + i) (j := 112+j) (by omega) (by omega) (by omega)
    (congrArg (fun p => (g.phys p).toNat) eq)

theorem Grants.outputBase (h : Grants g) (i j : Nat) (hi : i < 8) (hj : j < 2216) :
    slot g 120 + w i ≠ connection g.key + w j := by
  have sep := h.valid.layout.stackSeparate
  rw [h.valid.state,h.valid.stack] at sep
  exact (separate h.valid.ext h.vs sep h.inputFit (h.fs (j := 120) (by decide)) j hj i hi).symm

structure Text (g : Guest) (b : Address) (n : Nat) : Prop where
  valid : (Region.mk b n).Valid
  separate : (Region.mk (slot g 120) 8).Disjoint ⟨b,n⟩
  executable : ∀ j < n, g.lease.executable (b + w j)

theorem Grants.text (h : Grants g) (img : Linked.Image) (mem : img ∈ Linked.images .linuxRV)
    {n : Nat} (length : n ≤ (img.bytes ++ img.fetchSuffix).length) :
    Text g (Registered.imageAt .linuxRV g.a.b img) n := by
  let b := Registered.imageAt .linuxRV g.a.b img
  have hit : (b,img.bytes ++ img.fetchSuffix) ∈ Registered.blocks .linuxRV g.a.b :=
    List.mem_append_left _ (List.mem_map.mpr ⟨img,mem,rfl⟩)
  obtain ⟨valid,_,_,away,loaded⟩ := h.loaded.mapping _ hit
  refine ⟨Nat.le_trans (Nat.add_le_add_left length _) valid,?_,fun j hj => (loaded j (Nat.lt_of_lt_of_le hj length)).2⟩
  intro p sp code
  refine away p ⟨code.1,Nat.lt_of_lt_of_le code.2 (Nat.add_le_add_left length _)⟩ ?_
  change (stack g).Contains p
  change (slot g 120).toNat ≤ p.toNat ∧ p.toNat < (slot g 120).toNat+8 at sp
  rw [h.slotNat (by decide)] at sp
  change g.fp.toNat ≤ p.toNat ∧ p.toNat < g.fp.toNat+128
  omega

theorem Grants.recordText (h : Grants g) : Text g (g.base-672) 42 :=
  h.text (Linked.recordAt .linuxRV) (by simp [Linked.images]) (by change 42 ≤ 44;decide)
theorem Grants.spaceText (h : Grants g) : Text g (g.base-2544) 20 :=
  h.text (Linked.space .linuxRV) (by simp [Linked.images]) (by change 20 ≤ 22;decide)

theorem Grants.evenAt (h : Grants g) (off : Nat) (a : off%2 = 0) (i : Nat) (e : i%2 = 0) :
    Sail.BitVec.access (g.base - w off + w i) 0 = 0#1 := by
  have start := h.codeAligned
  have bit : (g.base - w off + w i).toNat % 2 = 0 := by
    simp only [w,BitVec.toNat_add,BitVec.toNat_sub,BitVec.toNat_ofNat]
    omega
  change BitVec.ofBool ((g.base - w off + w i).toNat.testBit 0) = _
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.pow_zero,Nat.div_one,bit];rfl


end Quic.DropSpaceRecords.RISCV64
