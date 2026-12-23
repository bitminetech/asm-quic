import Proofs.QuicUnprotectARM64Equal
import Proofs.QuicUnprotectARM64Out

namespace Quic.Unprotect.ARM64
open Quic.HkdfExtract (atByte within plus Stack Delta inside)
open Quic.Random (offset)
open Arm64 Quic.Baseline Quic.TlsHash.ARM64
open Quic.HeapFree.Registered (Event)
open Quic.TPWrite.ARM64.Access (Retained keep store64 store8)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000

variable {os : OS} {base : Address} {s t u : State} {a : Address} {m : Memory} {i j k : Nat}

open Quic.MessageHash.ARM64 (writable)
variable {n ret : Nat} {src : Address} {l : Memory}


open Crypto.Baseline (BorrowScope)
variable {scope : BorrowScope}


open Quic.InstallKeys.ARM64 (wordRead)

theorem boundRun {log : Trace} (h : Run os base s scope log) : steps log ≤ 4000500 := by
  cases log with
  | short path =>
    have bound : path.length ≤ 24 := h.2.1
    exact Nat.le_trans bound (by decide)
  | full pre tail =>
    obtain ⟨_,t,⟨v,⟨_,_,_,guard,⟨_,_,_,front,nested,backStep,back⟩,_,launch,_⟩,child⟩,
      ⟨_,_,_,_,prepare,mask,_,send,_⟩⟩ := h
    obtain ⟨_,_,_,before,_,aes,_,after⟩ := child.1
    have hdr : tail.header.length = 17 := by
      obtain ⟨_,eq,_⟩ := mask
      rw [eq];rfl
    have copy : (pre.start.copy.nested.map List.length).getD 0 ≤ 18 := by
      cases eq : pre.start.copy.nested with
      | none => decide
      | some events =>
        rw [eq] at nested
        exact Nat.le_of_eq nested.2
    simp only [steps]
    unfold Quic.HpCore.aesLimit at aes
    omega

end Quic.Unprotect.ARM64
