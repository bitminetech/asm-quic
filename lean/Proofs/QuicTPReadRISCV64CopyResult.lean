import Proofs.QuicTPReadRISCV64CopyTail

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}


open Quic.Copy.RISCV64 (Snapshot RegistersPreserved destinationAt CopyScratch)

theorem CopyArrived.snapshot (h : CopyArrived a s cur last wire q) (e : Loaded l a)
    (regs : RegistersPreserved s t) (mem : Snapshot (copyInput a s cur).call (mapping a s) a.physical t)
    (seg : Segment a.b (bytes a a.initial) cur last v) (sz : v.length = 16) :
    ResidentFrame a.footprint s t ∧ TokenChange .linuxRV a.b (bytes a s) (bytes a t) ∧
      tokenValue .linuxRV a.b (bytes a t) = v := by
  have g := e.geometry
  let dst := tokenBase .linuxRV a.b
  have bound := h.size e
  obtain ⟨data,kept⟩ := mem
  rw [bound] at data kept
  have read (m : RAMMachine) (x : Address) : mappedRead a.physical m x = (bytes a m x.toNat).toBitVec := by
    simp only [bytes,mappedBytesView,if_pos x.isLt,BitVec.ofNat_toNat]
    rfl
  have ctrl : ControlsAgree s t := by
    intro r hr
    exact (regs r (by
      intro bad
      rcases bad with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [ScratchRegister] at hr)).symm
  refine ⟨⟨ctrl,?_,?_⟩,?_,?_⟩
  · intro index hit
    symm
    apply kept
    intro i hi eq
    apply (copyByte e hi).2
    rw [eq] at hit
    exact hit
  · intro index live
    by_cases hit : ∃ i < 16, index = (destinationAt dst a.physical i).toNat
    · obtain ⟨i,hi,rfl⟩ := hit
      exact Option.isSome_iff_exists.mpr ⟨_,data i hi⟩
    · rw [kept _ (fun i hi eq => hit ⟨i,hi,eq⟩)];exact live
  · intro x miss
    have eq : t.mem[(a.physical x).toNat]? = s.mem[(a.physical x).toNat]? := by
      apply kept
      intro i hi eq
      have same := (copyByte e hi).1 x (BitVec.eq_of_toNat_eq eq.symm)
      exact miss (same ▸ (g.tokenByte hi).1)
    have byte : mappedRead a.physical t x = mappedRead a.physical s x := by rw [mappedRead,mappedRead,eq]
    rw [read,read] at byte
    exact congrArg UInt8.ofBitVec byte
  · apply tokenReadback g sz
    intro i hi
    have row := data i (by omega)
    have eq : mappedRead a.physical t (Quic.Copy.address dst i) =
        mappedRead a.physical s (Quic.Copy.address cur i) := by
      change (t.mem[(destinationAt dst a.physical i).toNat]?).getD 0 = _
      have mapped := congrArg (fun b : Option (BitVec 8) => b.getD 0) row
      exact mapped
    rw [read,read] at eq
    exact eq.trans (congrArg UInt8.toBitVec ((h.mem.words.segment g seg).atIndex hi).2)

end Quic.TPRead.RISCV64
