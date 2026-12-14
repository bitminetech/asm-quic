import Proofs.QuicCrxCompactRISCV64ScanNext

noncomputable section
namespace Quic.CrxCompact.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.Baseline Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)

set_option maxRecDepth 12000
set_option maxHeartbeats 2000000

def counterTrace (l : Load .linuxRV) :=
  [plain l.actualEntry 60, plain l.actualEntry 64]

def scanTrace (l : Load .linuxRV) (s : Guest) (i : Nat) : Nat → List Observation
  | 0 => counterTrace l
  | n+1 => counterTrace l ++ (nextReads l s i ++
      if tooClose l s i then []
      else nextHighReads l s i ++
        if (lowWord l s (i+1)).toNat < (highWord l s (i+1)).toNat then scanTrace l s (i+1) n
        else [plain l.actualEntry 88])

def Scanned (l : Load .linuxRV) (s : Guest) (start : RAMMachine) (trace : List Observation) :
    Option Word → Prop
  | none => ∃ t : Cursor l s 300, Executes l s trace start t.cpu ∧ Initial t
  | some last => ∃ t : Cursor l s 92, Executes l s trace start t.cpu ∧ AtEnd t last

theorem prefixScan {l : Load .linuxRV} {s : Guest} {a b : RAMMachine} {first rest : List Observation}
    {out : Option Word} (run : Executes l s first a b) (after : Scanned l s b rest out) :
    Scanned l s a (first ++ rest) out := by
  cases out <;> obtain ⟨t,exec,post⟩ := after <;> exact ⟨t,chainAppend run exec,post⟩

theorem scanAll (entry : Entered machine l s) (i n : Nat) (size : i+n < 4)
    (c : Cursor l s 60) (h : Scan c i (n+1)) :
    Scanned l s c.cpu (scanTrace l s i n) (scanLoopEnd (rangeWords l s) i (highWord l s i) n) := by
  induction n generalizing i c with
  | zero =>
    have step := scanCounter entry c h (by decide)
    obtain ⟨t,exec,post⟩ := step
    exact ⟨t,exec,post.toAtEnd⟩
  | succ n ih =>
    have step := scanCounter entry c h (by omega)
    rw [if_neg (Nat.succ_ne_zero n)] at step
    obtain ⟨d,first,hd⟩ := step
    have low := nextLow entry d hd (by omega)
    rw [scanTrace,scanLoopEnd]
    apply prefixScan first
    by_cases close : tooClose l s i
    · rw [if_pos close] at low
      obtain ⟨e,read,he⟩ := low
      have fail : (rangeWords l s (i+1)).1.toNat ≤ (highWord l s i).toNat := close
      simp only [if_pos close, List.append_nil, fail,true_or,if_true]
      exact ⟨e,read,he.toInitial⟩
    rw [if_neg close] at low
    obtain ⟨e,read,he⟩ := low
    have gap : ¬(rangeWords l s (i+1)).1.toNat ≤ (highWord l s i).toNat := close
    simp only [if_neg close,gap,false_or]
    apply prefixScan read
    have upper := nextHigh entry e he (by omega)
    by_cases width : (lowWord l s (i+1)).toNat < (highWord l s (i+1)).toNat
    · rw [if_pos width] at upper
      obtain ⟨f,readHigh,hf⟩ := upper
      have ok : ¬(rangeWords l s (i+1)).2.toNat ≤ (rangeWords l s (i+1)).1.toNat :=
        Nat.not_le.mpr width
      simp only [if_pos width, if_neg ok]
      exact prefixScan readHigh (ih (i+1) (by omega) f hf)
    · rw [if_neg width] at upper
      obtain ⟨f,readHigh,hf⟩ := upper
      have bad : (rangeWords l s (i+1)).2.toNat ≤ (rangeWords l s (i+1)).1.toNat :=
        Nat.le_of_not_gt width
      simp only [if_neg width, if_pos bad]
      have depart := f.direct entry (by decide +kernel) 300 (by decide) 212
        (by change l.actualEntry + 88#64 + 212#64 = l.actualEntry + 300#64; bv_omega) rfl
      exact ⟨f.jump 300, chainAppend readHigh depart, hf.toInitial.jump 300⟩

theorem scanLength (l : Load .linuxRV) (s : Guest) (i n : Nat) :
    (scanTrace l s i n).length ≤ 2 + 7*n := by
  induction n generalizing i with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    have bound := ih (i+1)
    rw [scanTrace]
    split
    · simp [nextReads,counterTrace];omega
    · split <;> simp [nextReads,nextHighReads,counterTrace] <;> omega

theorem scanSafe (entry : Entered machine l s) (small : (countWord l s).toNat ≤ 4)
    (i n : Nat) (size : i+n < (countWord l s).toNat) :
    ∀ o ∈ scanTrace l s i n, Safe .linuxRV machine.image (machine.byte s) (key l s) o := by
  have atCounter : ∀ o ∈ counterTrace l, Safe .linuxRV machine.image (machine.byte s) (key l s) o := by
    intro o ho
    simp [counterTrace] at ho
    rcases ho with rfl | rfl
    · exact idleSafe entry 60 (by decide +kernel)
    · exact idleSafe entry 64 (by decide +kernel)
  induction n generalizing i with
  | zero => exact atCounter
  | succ n ih =>
    intro o mem
    rw [scanTrace] at mem
    simp only [List.mem_append] at mem
    rcases mem with counter | next | tail
    · exact atCounter _ counter
    · simp [nextReads] at next
      rcases next with rfl | rfl | rfl
      · exact idleSafe entry 68 (by decide +kernel)
      · simpa only [offsetZero] using
          slotReadSafe entry small (i+1) (by omega) 0 (by decide) 72 (by decide +kernel)
      · exact idleSafe entry 76 (by decide +kernel)
    · split at tail
      · contradiction
      rcases List.mem_append.mp tail with high | further
      · simp [nextHighReads] at high
        rcases high with rfl | rfl
        · exact slotReadSafe entry small (i+1) (by omega) 8 (by decide) 80 (by decide +kernel)
        · exact idleSafe entry 84 (by decide +kernel)
      · split at further
        · exact ih (i+1) (by omega) _ further
        · simp only [List.mem_singleton] at further
          subst o
          exact idleSafe entry 88 (by decide +kernel)

end Quic.CrxCompact.RISCV64
