import Proofs.QuicShellClockRISCV64Reply
import Proofs.QuicShellClockRISCV64Exit

noncomputable section
namespace Quic.ShellTime.RISCV64.ClockProof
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



open Quic.ShellClock (Bytes)
open Quic.ShellSockaddr.RISCV64 (read)

theorem entropyPrefix (e : Loaded c l p s) {xs ys : Bytes} (len : xs.length+n = 32)
    (pos : 0 < n) (num : (args t).number = 278)
    (dst : dest t = Clock.remaining p xs.length n)
    (r : Reply c p t (.delivered ys) u)
    (stable : Stable c s t) (prior : ∀ i (hi : i < xs.length), t.mem[(c.physical (plus p.arg (16 + i))).toNat]? = some xs[i]) :
    word u (c.physical p.arg) = word t (c.physical p.arg) ∧
    word u (c.physical (p.arg+8)) = word t (c.physical (p.arg+8)) ∧
    ∀ i (hi : i < (xs ++ ys).length),
      u.mem[(c.physical (plus p.arg (16 + i))).toNat]? = some (xs ++ ys)[i] := by
  have g := e.geometry
  have fits := Clock.room g (Nat.le_of_eq len) pos
  have earlier (j : Nat) (hj : j < 16+xs.length) :
      u.mem[(c.physical (plus p.arg j)).toNat]? = t.mem[(c.physical (plus p.arg j)).toNat]? := by
    apply r.outside
    rw [writes,num,if_neg (by decide)]
    rintro ⟨v,hv,eq⟩
    have hit : (dest t).Contains v := Clock.touchedInside r.written hv
    rw [dst] at hit
    have same := e.injective v _ (fits.2 v hit) (Clock.inBuffer g (by omega)) eq
    exact Clock.past g (Nat.le_of_eq len) pos hj (same ▸ hit)
  have header (j : Nat) (hj : j = 0 ∨ j = 8) :
      word u (c.physical (plus p.arg j)) = word t (c.physical (plus p.arg j)) := by
    apply wordCongr
    intro i hi
    rw [← e.linear j (by rcases hj with rfl | rfl <;> unfold AlignedWord <;> decide) i hi]
    have inc : plus (plus p.arg j) i = plus p.arg (j + i) := by
      unfold plus; rw [BitVec.add_assoc,BitVec.ofNat_add]
    rw [inc];exact earlier _ (by omega)
  refine ⟨by simpa [plus] using header 0 (.inl rfl),header 8 (.inr rfl),?_⟩
  apply Clock.join (p := p) (xs := xs) (ys := ys) (read := fun v => u.mem[(c.physical v).toNat]?)
  · intro i hi
    exact (earlier (16 + i) (by omega)).trans (prior i hi)
  · intro i hi
    have w := r.written
    change ys.length ≤ (dest t).size ∧ (∀ j (hj : j < ys.length),
      read u (c.physical (plus (dest t).base j)) = ys[j]) at w
    rw [dst] at w
    have hit := fits.2 _ (offset_in fits.1
      (show inside (Clock.remaining p xs.length n) (plus p.arg (16+xs.length)) n from
        ⟨Nat.le_refl _,Nat.le_refl _⟩) (Nat.lt_of_lt_of_le hi w.1))
    have backing := r.resident _ (stable.resident _ (e.backing _ hit))
    have val := w.2 i hi
    change (u.mem[(c.physical (plus (plus p.arg (16+xs.length)) i)).toNat]?).getD 0 = ys[i] at val
    change (u.mem[(c.physical (plus (plus p.arg (16+xs.length)) i)).toNat]?).isSome at backing
    cases h : u.mem[(c.physical (plus (plus p.arg (16+xs.length)) i)).toNat]? <;>
      rw [h] at backing val <;> simp at backing val ⊢ <;> assumption

end Quic.ShellTime.RISCV64.ClockProof
