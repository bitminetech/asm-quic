import Proofs.QuicShellSockaddrRISCV64
import Proofs.QuicShellWaitTimeout
import Proofs.QuicShellWaitRISCV64RowFrame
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



def row (c : Layout) (i : Nat) := plus c.stack (112+8 * i)

def makeRow (c : Layout) (i : Nat) (t : RAMMachine) (fd : Word) :=
  four (four t (row c i) fd) (plus c.stack (116+8 * i)) 1

theorem rowPlus (c : Layout) (i : Nat) :
    row c i+4 = plus c.stack (116+8 * i) := by
  rw [show 116+8 * i = 112+8 * i+4 by omega]
  simp [row,plus,BitVec.ofNat_add,BitVec.add_assoc]

theorem apart (a : Word) {i j : Nat} (hi : i < 2^64) (hj : j < 2^64)
    (ne : i ≠ j) : plus a i ≠ plus a j := by
  intro eq
  have same := congrArg (fun x : Word => (x-a).toNat) eq
  simp only [plus,BitVec.add_comm a,BitVec.add_sub_cancel,BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt hi,Nat.mod_eq_of_lt hj] at same
  exact ne same

theorem keepFour (t : RAMMachine) (v a : Word) (d n : Nat) (lo : n+4 ≤ d ∨ d+4 ≤ n)
    (hi : d+4 < 2^64) (top : n+4 < 2^64) :
    dword (four t (plus a d) v) (plus a n) = dword t (plus a n) := by
  have same (i : Nat) (h : i < 4) :
      Quic.ShellSockaddr.RISCV64.read (four t (plus a d) v) (plus (plus a n) i) =
        Quic.ShellSockaddr.RISCV64.read t (plus (plus a n) i) := by
    unfold Quic.ShellSockaddr.RISCV64.read
    rw [fourAway _ _ _ _ ?_]
    intro j hj
    simpa only [plus,BitVec.add_assoc,BitVec.ofNat_add] using
      apart a (i := n + i) (j := d+j) (by omega) (by omega) (by omega)
  have h0 := same 0 (by decide)
  have h1 := same 1 (by decide)
  have h2 := same 2 (by decide)
  have h3 := same 3 (by decide)
  simp [plus] at h0 h1 h2 h3
  simp [dword,plus,h0,h1,h2,h3]

theorem prefixStep {w : Resources} {i : Nat} (hi : i < 4) (lt : i < w.sockets.length)
    (h : Prefix c w i t) : Prefix c w (i+1) (makeRow c i t w.sockets[i]) := by
  intro j bound lj
  rw [Wait.Row,if_neg (by decide)]
  rw [show plus c.stack (112+8 * j)+4 = _ from rowPlus c j]
  unfold makeRow row
  by_cases eq : j = i
  · subst j
    rw [keepFour _ _ _ _ _ (by omega) (by omega) (by omega),readFour,readFour]
    exact ⟨rfl,rfl⟩
  have old := h j (by omega) lj
  rw [Wait.Row,if_neg (by decide),show plus c.stack (112+8 * j)+4 = _ from rowPlus c j] at old
  rw [keepFour _ _ _ _ _ (by omega) (by omega) (by omega),
    keepFour _ _ _ _ _ (by omega) (by omega) (by omega),
    keepFour _ _ _ _ _ (by omega) (by omega) (by omega),
    keepFour _ _ _ _ _ (by omega) (by omega) (by omega)]
  exact old

end Quic.ShellTime.RISCV64.WaitProof
