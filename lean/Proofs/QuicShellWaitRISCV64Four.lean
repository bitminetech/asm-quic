import Proofs.QuicShellSockaddrRISCV64
import Proofs.QuicShellWaitTimeout
import Proofs.QuicShellWaitRISCV64Load
import Proofs.QuicShellWaitFlow

noncomputable section
namespace Quic.ShellTime.RISCV64.WaitProof
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Sail.ConcurrencyInterfaceV1.PreSail
open Quic.RISCV64.LinuxRAM hiding Address
open Quic.RISCV64.WordRAM
open Quic.ShellInit.RISCV64 (r Holds alignedOffset wordRegs read2 write2 add_immediate
  read5 read6 read9 read10 read11 read18 write5 write6 write9 write10 write11 write18
  executeLoad run_store_word)

set_option maxRecDepth 24000
set_option maxHeartbeats 3000000

variable {c : Layout} {p : Key} {l : Load .linuxRV} {s t u : RAMMachine} {n k : Nat}




open Quic.ShellWait (delay)




open Quic.ShellWait (Resources)




open Quic.ShellSockaddr.RISCV64 (read patch patchLookup patchOutside)

def four (s : RAMMachine) (a v : Word) :=
  patch s a (n := 4) (v.extractLsb' 0 32)

theorem fourRegs (s : RAMMachine) (a v : Word) :
    (four s a v).regs = s.regs := by
  unfold four patch
  generalize List.range 4 = bytes
  induction bytes generalizing s with
  | nil => rfl
  | cons i _ ih => exact ih (patchRAM s (a + BitVec.ofNat 64 i) ((v.extractLsb' 0 32).extractLsb' (8 * i) 8))

theorem fourAway (s : RAMMachine) (a v x : Word)
    (no : ∀ j < 4, x ≠ plus a j) :
    (four s a v).mem[x.toNat]? = s.mem[x.toNat]? := by
  refine patchOutside s a 4 _ x (by decide) ?_
  rintro ⟨i,hi,eq⟩
  exact no i hi eq

theorem readFour (s : RAMMachine) (a v : Word) : dword (four s a v) a = v.setWidth 32 := by
  unfold dword four Quic.ShellSockaddr.RISCV64.read
  simp only [patchLookup _ _ 4 _ _ (by decide),BitVec.add_comm a,BitVec.add_sub_cancel,
    BitVec.sub_self]
  simp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have cases : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 19 ∨ i = 20 ∨ i = 21 ∨ i = 22 ∨ i = 23 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 ∨ i = 30 ∨ i = 31 := by omega
  rcases cases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [BitVec.getElem_append, BitVec.getElem_extractLsb']
  all_goals repeat (rw [BitVec.getElem_append]; simp)
  all_goals simp [BitVec.getElem_extractLsb']

end Quic.ShellTime.RISCV64.WaitProof
