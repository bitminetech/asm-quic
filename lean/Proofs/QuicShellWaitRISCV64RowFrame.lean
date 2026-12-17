import Proofs.QuicShellSockaddrRISCV64
import Proofs.QuicShellWaitTimeout
import Proofs.QuicShellWaitRISCV64Four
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


theorem fourOutside (s : RAMMachine) (a v : Word) (x : Nat)
    (no : ∀ j < 4, x ≠ (plus a j).toNat) :
    (four s a v).mem[x]? = s.mem[x]? := by
  unfold four patch
  generalize hs : List.range 4 = xs
  have bound : ∀ i ∈ xs, i < 4 := by simp [← hs]
  clear hs
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    rw [List.foldl_cons,ih _ (fun j hj => bound j (List.mem_cons_of_mem _ hj))]
    exact patchRAM_outside _ _ _ _ (no i (bound i (by simp)))

theorem Saved.four (e : Loaded c l p s) (h : Saved c p s t 13)
    {d : Nat} (lo : 112 ≤ d) (hi : d+4 ≤ 144) (v : Word) :
    Saved c p s (WaitProof.four t (plus c.stack d) v) 13 := by
  have good (i : Nat) (bi : i < 4) : transient c p (plus (plus c.stack d) i) := by
    apply scratchRegion e lo (n := 4) (by omega)
    have addr := Quic.HeapAlloc.Registered.offset_nat e.stackValid (d := d) (w := 4)
      (by change d+4 ≤ 176;omega) (by decide)
    have valid := e.stackValid
    change c.stack.toNat+176 ≤ 2^64 at valid
    change (plus c.stack d).toNat = c.stack.toNat+d at addr
    have ok : (Region.mk (plus c.stack d) 4).Valid := by
      change (plus c.stack d).toNat+4 ≤ 2^64;omega
    exact offset_in ok (show inside (Region.mk (plus c.stack d) 4) (plus c.stack d) 4 from
      ⟨Nat.le_refl _,Nat.le_refl _⟩) bi
  refine ⟨⟨by rw [fourRegs];exact h.stable.controls,?_,h.stable.resident.trans
    (RetainsRAM.patchList t (plus c.stack d) (List.range 4)
      (fun i => (v.extractLsb' 0 32).extractLsb' (8 * i) 8))⟩,?_,?_⟩
  · intro i prot
    rw [fourOutside _ _ _ _ (fun j hj eq => (transientChange e (good j hj)).2 (eq ▸ prot))]
    exact h.stable.protectedBytes i prot
  · intro i hi j hj
    rw [fourAway _ _ _ _ ?_]
    · exact h.saved i hi j hj
    intro a ha eq
    exact transientAway e hi hj (eq.symm ▸ good a ha)
  · intro x away
    rw [fourAway _ _ _ _ ?_]
    · exact h.frame x away
    intro a ha eq
    exact away (eq.symm ▸ (good a ha).1)

theorem storeEff (e : Loaded c l p s) (f : Stable c s t)
    (d : Nat) (lo : 112 ≤ d) (hi : d+4 ≤ 144) (mult : d%4 = 0)
    (src : regidx) (base v : Word) (imm : BitVec 12)
    (target : base + imm.signExtend 64 = plus (p.frame .wait .linuxRV) d)
    (reg : (rX_bits src).run t = .ok v t)
    (ptr : (rX_bits (r 6)).run t = .ok base t) :
    (execute_STORE imm src (r 6) 4).run t =
      .ok (.Retire_Success ()) (four t (plus c.stack d) v) := by
  have grant := e.rowWrite t f d lo hi mult
  have controls := e.deadlineRead t f
  obtain ⟨bits,status,mp⟩ := controls.mstatus
  obtain ⟨mode,trans⟩ := controls.mode
  have al := stackAlign e.geometry
  have aligned : (plus (p.frame .wait .linuxRV) d).toNat % 4 = 0 := by
    rw [plus,BitVec.toNat_add,BitVec.toNat_ofNat,Nat.mod_mod_of_dvd _ (by decide : 4 ∣ 2^64)]
    omega
  apply Quic.ShellSockaddr.RISCV64.executeStore imm 4 v (by decide) (by decide) reg
  apply Quic.ShellSockaddr.RISCV64.registerWrite _ ptr (by rw [target];exact grant)
  rw [target]
  exact Quic.ShellSockaddr.RISCV64.virtualWrite4 grant aligned bits mode status mp
    ((f.controls .cur_privilege (by decide)).trans e.privilege) trans _

end Quic.ShellTime.RISCV64.WaitProof
