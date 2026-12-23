import Proofs.QuicUnprotectRISCV64Equal
import Proofs.QuicUnprotectRISCV64Out

noncomputable section
namespace Quic.Unprotect.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.Unprotect.Registered
open Quic.HkdfExtract (atByte within Stack Delta inside plus)

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}


variable {z w : RAMMachine} {off n i j k m pc pc2 len root : Nat} {next v x y src : Address}





open Quic.InstallKeys.RISCV64 (wordRead)

theorem boundRun {log : Trace} (h : Run p base s perm log) : steps log ≤ 4000500 := by
  cases log with
  | short path =>
    have bound : path.length ≤ 39 := h.2.1
    exact Nat.le_trans bound (by decide)
  | full pre tail =>
    obtain ⟨_,t,⟨v,⟨_,_,_,guard,⟨_,_,_,front,nested,backStep,back⟩,_,launch,_⟩,child⟩,
      ⟨_,_,_,_,prepare,mask,_,send,_⟩⟩ := h
    obtain ⟨_,_,_,before,_,aes,_,_,after⟩ := child.1
    have hdr : tail.header.length = 17 := by
      obtain ⟨_,_,_,_,eq,_⟩ := mask
      rw [eq];rfl
    have copy : (pre.start.copy.nested.map List.length).getD 0 ≤ 121 := by
      cases eq : pre.start.copy.nested with
      | none => decide
      | some events =>
        rw [eq] at nested
        exact nested.2
    simp only [steps]
    unfold Quic.HpCore.aesLimit at aes
    omega

end Quic.Unprotect.RISCV64
