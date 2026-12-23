import Proofs.QuicUnprotectX86Equal
import Proofs.QuicUnprotectX86Out

namespace Quic.Unprotect.X86_64
open X86 Quic.TlsHash.X86_64
open Quic.HeapFree.Registered (Event)
open Quic.Unprotect.Registered
open Quic.HkdfExtract (atByte within Delta inside plus)

set_option maxRecDepth 24000
set_option maxHeartbeats 2400000
attribute [local irreducible] x86Image x86Sites Crypto.X86_64.image

variable {os : OS} {base : Val} {s t u : Cpu} {a : Val} {m : Mem} {i j k : Nat}
variable {n ret : Nat} {v src : Val} {l : Mem}



open Crypto.Baseline (Authority)
variable {auth : Authority}


open Quic.InstallKeys.X86_64 (wordRead)

theorem boundRun {log : Trace} (h : Run os base s auth log) : steps log ≤ 4000500 := by
  cases log with
  | short path =>
    have bound : path.length ≤ 26 := h.2.1
    exact Nat.le_trans bound (by decide)
  | full pre tail =>
    obtain ⟨_,t,⟨v,⟨_,_,_,guard,⟨_,_,_,front,nested,backStep,back⟩,_,launch,_⟩,child⟩,
      ⟨_,_,_,_,prepare,mask,_,send,_⟩⟩ := h
    obtain ⟨_,_,_,before,_,aes,_,after⟩ := child.1
    have hdr : tail.header.length = 17 := by
      obtain ⟨_,eq,_⟩ := mask
      rw [eq];rfl
    have copy : (pre.start.copy.nested.map List.length).getD 0 ≤ 20 := by
      cases eq : pre.start.copy.nested with
      | none => decide
      | some events =>
        rw [eq] at nested
        exact Nat.le_of_eq nested.2
    simp only [steps]
    unfold Quic.HpCore.aesLimit at aes
    omega

end Quic.Unprotect.X86_64
