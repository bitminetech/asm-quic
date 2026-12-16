import Proofs.RISCV64ResidentWord
import Proofs.QuicDerIntPutRISCV64Scan

set_option maxRecDepth 100000

noncomputable section
namespace Quic.DerIntPut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Put24.Contract (Load)

def byteStore (s : Guest) (t : RAMMachine) (a : Address) (v : BitVec 8) (next : Address) : RAMMachine :=
  put (patchRAM (put t .nextPC next) (s.physicalAt a) v) .PC next

def wordStore (s : Guest) (t : RAMMachine) (a : Address) (v next : Address) : RAMMachine :=
  put (patchWord (put t .nextPC next) (s.physicalAt a) v) .PC next

theorem MachineFrame.storeByte {l s t} (entry : Loaded l s) (f : MachineFrame s t)
    (a : Address) (writable : Writable (key l s) a) (v : BitVec 8) (next : Address) :
    MachineFrame s (byteStore s t a v next) := by
  have n := resident_put s.footprint t .nextPC next (by simp [ScratchRegister])
  have b := resident_patch s.footprint (put t .nextPC next) (s.physicalAt a) v (entry.outputUnprotected a writable)
  exact ⟨resident_trans f.1 (resident_trans (resident_trans n b)
    (resident_put _ _ _ _ (by simp [ScratchRegister]))), f.2⟩

theorem MachineFrame.storeWord {l s t} (entry : Loaded l s) (f : MachineFrame s t)
    (v next : Address) : MachineFrame s (wordStore s t (key l s).written v next) := by
  have n := resident_put s.footprint t .nextPC next (by simp [ScratchRegister])
  have separate (i : Nat) (hi : i < 8) :
      ¬s.footprint (address (s.physicalAt (key l s).written) i).toNat := by
    rw [← entry.lengthPhysical i hi]
    exact entry.outputUnprotected _ (Or.inr (contains_address entry.geometry.writtenValid hi))
  have b := resident_patchWord s.footprint (put t .nextPC next) (s.physicalAt (key l s).written) v separate
  exact ⟨resident_trans f.1 (resident_trans (resident_trans n b)
    (resident_put _ _ _ _ (by simp [ScratchRegister]))), f.2⟩

theorem wordStore_regs (s : Guest) (t : RAMMachine) (a v n : Address) :
    (wordStore s t a v n).regs = (setPCs t n).regs := rfl

theorem byteStore_regs (s : Guest) (t : RAMMachine) (a : Address) (v : BitVec 8) (n : Address) :
    (byteStore s t a v n).regs = (setPCs t n).regs := rfl

theorem wordStore_mem (s : Guest) (t : RAMMachine) (a v n : Address) :
    (wordStore s t a v n).mem = (patchWord t (s.physicalAt a) v).mem := rfl

theorem byteStore_mem (s : Guest) (t : RAMMachine) (a : Address) (v : BitVec 8) (n : Address) :
    (byteStore s t a v n).mem = (patchRAM t (s.physicalAt a) v).mem := rfl

theorem patchWord_mem_congr {s t : RAMMachine} (mem : t.mem = s.mem) (a v : Address) :
    (patchWord t a v).mem = (patchWord s a v).mem := by
  unfold patchWord
  generalize List.range 8 = xs
  induction xs generalizing t s with
  | nil => exact mem
  | cons i is ih =>
    simp only [List.foldl_cons]
    apply ih
    simp only [patchRAM, mem]

theorem frameLiveByte {l s} (h : Loaded l s) {t : RAMMachine}
    (f : MachineFrame s t) (i : Nat) (hi : i < 32) :
    liveByte s t (address (key l s).src i) = liveByte s s.machine (address (key l s).src i) := by
  unfold liveByte
  rw [← f.1.2 _ (h.sourceProtected i hi)]

end Quic.DerIntPut.RISCV64
