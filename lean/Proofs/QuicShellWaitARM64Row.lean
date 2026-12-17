import Proofs.QuicShellWaitARM64RowFrame



namespace Quic.ShellTime.ARM64.WaitProof
open Quic.Baseline
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapFree.Registered (inside Event)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.Put24.Contract (Load Profile)
open Arm64

open Quic.ShellWait (Resources)
variable {w : Resources}
variable {os : OS} {l : Load (profile os)} {p : Key} {s t u : State} {es : List Action}
  {m z : Memory} {n k i : Nat}
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000
set_option linter.unusedSimpArgs false


def row (os : OS) (p : Key) (i : Nat) :=
  plus (Wait.arrayBase (profile os) p) (Wait.stride os*i)

theorem rowAddress (os : OS) (p : Key) (i : Nat) :
    row os p i = plus (p.frame .wait (profile os))
      (Wait.arrayOffset (profile os)+Wait.stride os*i) := by
  simp [row,Wait.arrayBase,plus,BitVec.ofNat_add,BitVec.add_assoc]

theorem rowInside (g : Geometry .wait (profile os) p) (hi : i < 4) :
    ∀ x, Slice (row os p i) (Wait.stride os) x → transient os p x := by
  rintro x ⟨j,hj,rfl⟩
  rw [rowAddress]
  refine tempAt g (n := Wait.stride os) ?_ ?_ hj
  all_goals cases os <;> simp [profile,Wait.arrayOffset,Wait.stride,frameSize,image] <;> omega

theorem earlier (os : OS) (p : Key) (hi : i < 4) {j b n : Nat} (lt : j < i)
    (fit : b+n ≤ Wait.stride os) (k : Nat) (hk : k < n) :
    ¬ Slice (row os p i) (Wait.stride os) (row os p j+BitVec.ofNat 64 b+BitVec.ofNat 64 k) := by
  rintro ⟨a,ha,eq⟩
  have size : Wait.stride os = 8 ∨ Wait.stride os = 16 := by cases os <;> decide
  apply offsetAway (a := Wait.arrayBase (profile os) p) (i := Wait.stride os*j+(b+k))
    (j := Wait.stride os*i+a)
  · rcases size with h | h <;> rw [h] <;> omega
  · rcases size with h | h <;> rw [h] <;> omega
  · rcases size with h | h <;> simp only [h] at fit ha ⊢ <;> omega
  · simpa only [row,plus,BitVec.ofNat_add,BitVec.add_assoc] using eq

theorem prefixStep {m z : Memory} (hi : i < 4) (lt : i < w.sockets.length)
    (prev : Prefix os p w i m) (out : z = makeRow os m (row os p i) w.sockets[i]) :
    Prefix os p w (i+1) z := by
  subst z
  have fr := makeFrame os m (row os p i) w.sockets[i]
  intro j bound lj
  by_cases eq : j = i
  · subst j;exact makeRead _ _ _ _
  have old := prev j (by omega) lj
  by_cases win : os = .windows
  · rw [Wait.Row,if_pos win] at old ⊢
    have same := MemoryFrame.read64 fr (row os p j) (by
      simpa using earlier os p hi (j := j) (b := 0) (n := 8) (by omega)
        (by rw [Wait.stride,if_pos win];decide))
    exact ⟨same.trans old.1,(MemoryFrame.read32 fr _ (earlier os p hi (j := j) (b := 8) (n := 4)
      (by omega) (by rw [Wait.stride,if_pos win];decide))).trans old.2⟩
  · rw [Wait.Row,if_neg win] at old ⊢
    have same := MemoryFrame.read32 fr (row os p j) (by
      simpa using earlier os p hi (j := j) (b := 0) (n := 4) (by omega)
        (by rw [Wait.stride,if_neg win];decide))
    exact ⟨same.trans old.1,(MemoryFrame.read32 fr _ (earlier os p hi (j := j) (b := 4) (n := 4)
      (by omega) (by rw [Wait.stride,if_neg win];decide))).trans old.2⟩

theorem timeAfterRow (hi : i < 4) {us : Nat} (h : Timeout p us m)
    (fr : MemoryFrame (Slice (row .linux p i) 8) m z) : Timeout p us z := by
  have away (b : Nat) (limit : b ≤ 8) (j : Nat) (hj : j < 8) :
      ¬ Slice (row .linux p i) 8
        (Wait.timeout .linuxArm p + BitVec.ofNat 64 b + BitVec.ofNat 64 j) := by
    rintro ⟨k,hk,eq⟩
    let a := Wait.arrayOffset .linuxArm
    have small : a ≤ 96 := by unfold a;decide
    apply offsetAway (a := p.frame .wait .linuxArm) (i := (a+32)+(b+j)) (j := a+(8*i+k))
      (by omega) (by omega) (by omega)
    simpa only [row,Wait.timeout,Wait.arrayBase,profile,Wait.stride,plus,BitVec.ofNat_add,
      BitVec.add_assoc,if_neg (by decide : OS.linux ≠ .windows),a] using eq
  exact ⟨(MemoryFrame.read64 fr _ (by simpa using away 0 (by decide))).trans h.1,
    (MemoryFrame.read64 fr _ (away 8 (by decide))).trans h.2⟩

end Quic.ShellTime.ARM64.WaitProof
