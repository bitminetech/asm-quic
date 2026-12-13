import Proofs.QuicRecvPNRISCV64Scan

noncomputable section
namespace Quic.RecvPN.RISCV64
open Quic.RISCV64.LinuxRAM
open Quic.Put24.Contract (Load)
open Linked (addr)

set_option maxHeartbeats 1800000

def scanChoice (g : Guest) (i : Nat) : Nat → Nat × Nat
  | 0 => (i,150)
  | fuel + 1 =>
    if classificationExit g i = 128 then scanChoice g (i + 1) fuel else (i,classificationExit g i)

def walkEvents (l : Load .linuxRV) (g : Guest) (i : Nat) : Nat → List Access
  | 0 => [event (addr l.actualEntry 52) 4]
  | fuel + 1 =>
    [event (addr l.actualEntry 52) 4] ++ endpointEvents l g i ++ classificationEvents l g i ++
      if classificationExit g i = 128 then
        [event (addr l.actualEntry 128) 2, event (addr l.actualEntry 130) 2] ++ walkEvents l g (i + 1) fuel
      else []

inductive WalkExit (l : Load .linuxRV) (g : Guest) : Nat × Nat → RAMMachine → Prop where
  | exhausted {i s} : ScanHead l g 150 i s → i = (machineCount g).toNat → WalkExit l g (i,150) s
  | found {i s} : CellHead l g (classificationExit g i) i s → classificationExit g i ≠ 128 →
    i < (machineCount g).toNat → WalkExit l g (i,classificationExit g i) s

theorem walk {l : Load .linuxRV} {g : Guest} (loaded : Loaded l g) (legal : (machineCount g).toNat ≤ 12)
    {i fuel : Nat} (sized : i + fuel = (machineCount g).toNat) {s : RAMMachine} (head : ScanHead l g 52 i s) :
    ∃ t, Fragment l g s (walkEvents l g i fuel) [] t ∧ WalkExit l g (scanChoice g i fuel) t := by
  induction fuel generalizing i s with
  | zero =>
    obtain ⟨t, run, done⟩ := countGuard loaded head (by omega) legal
    have endOfRanges : i = (machineCount g).toNat := by omega
    rw [if_neg (by omega : ¬ i < (machineCount g).toNat)] at done
    exact ⟨t, run, .exhausted done endOfRanges⟩
  | succ fuel ih =>
    have active : i < (machineCount g).toNat := by omega
    obtain ⟨a, guard, setup⟩ := countGuard loaded head (by omega) legal
    rw [if_pos active] at setup
    obtain ⟨b, loads, cell⟩ := readEndpoints loaded setup (by omega)
    obtain ⟨c, compares, routed⟩ := classifyCell loaded cell
    by_cases again : classificationExit g i = 128
    · rw [again] at routed
      obtain ⟨u, advance, advanced⟩ := advanceScan loaded routed
      obtain ⟨t, tail, result⟩ := ih (by omega) advanced
      simp only [walkEvents, scanChoice, if_pos again]
      exact ⟨t, ((guard.append loads).append compares).append (advance.append tail), result⟩
    · simp only [walkEvents, scanChoice, if_neg again, List.append_nil]
      exact ⟨c, (guard.append loads).append compares, .found routed again active⟩

theorem classificationOptions (g : Guest) (i : Nat) :
    classificationExit g i = 132 ∨ classificationExit g i = 172 ∨
    classificationExit g i = 128 ∨ classificationExit g i = 86 := by
  unfold classificationExit
  split <;> first | exact Or.inl rfl | split <;> first | exact Or.inr (Or.inl rfl) |
    split <;> first | exact Or.inr (Or.inr (Or.inl rfl)) | exact Or.inr (Or.inr (Or.inr rfl))

theorem classificationLength (l : Load .linuxRV) (g : Guest) (i : Nat) :
    (classificationEvents l g i).length ≤ 4 := by
  unfold classificationEvents
  split
  · simp +decide
  · split <;> simp +decide

theorem walkLength (l : Load .linuxRV) (g : Guest) (i fuel : Nat) :
    (walkEvents l g i fuel).length ≤ 11 * fuel + 1 := by
  induction fuel generalizing i with
  | zero => simp [walkEvents]
  | succ fuel ih =>
    have classification := classificationLength l g i
    have tail := ih (i + 1)
    unfold walkEvents
    simp only [List.length_append, endpointEvents, List.length_cons, List.length_nil]
    split <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega

end Quic.RecvPN.RISCV64
