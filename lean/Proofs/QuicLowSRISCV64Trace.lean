import Proofs.QuicLowSBaseline
import Proofs.QuicLowSRISCV64Finish
import Proofs.QuicLowSRISCV64CompareSetup
import Proofs.QuicLowSRISCV64CompareSpec

set_option maxRecDepth 1000000
set_option maxHeartbeats 4000000

namespace Quic.LowS.RISCV64
open EthLib.Base.ByteOrder
open EthLib.Cryptography.Secp256k1 (Fn)

def traceRoute (p : Public) : List Access :=
  let s := ofBE p.bytes.toList
  prefixEvents p ++ [event p.entry 28] ++
  if s = 0 then finishEvents p false else
  setupEvents p .half ++ compareTrace p .half 0 32 ++
  if s ≤ Fn.modulus / 2 then finishEvents p true else
  setupEvents p .order ++ compareTrace p .order 0 32 ++
  if s < Fn.modulus then subSetupEvents p ++ subtractTrace p 32 ++ finishEvents p true
  else finishEvents p false

def TraceSafe (p : Public) (es : List Access) : Prop :=
  ∀ e ∈ es, e.pc ∈ sites.map (address p.entry) ∧
    (region p.entry 196).Contains e.pc ∧ AllowsRead .linuxRV p e.read ∧ AllowsWrite p e.write

theorem TraceSafe.append {p a b} (left : TraceSafe p a) (right : TraceSafe p b) :
    TraceSafe p (a ++ b) := by
  intro e he
  rcases List.mem_append.mp he with h | h
  · exact left e h
  · exact right e h

private theorem siteSafe {p : Public} {e : Access} (h : EntryGeometry .linuxRV p)
    {i : Nat} (inside : i ∈ sites) (pc : e.pc = address p.entry i)
    (read : AllowsRead .linuxRV p e.read) (write : AllowsWrite p e.write) :
    e.pc ∈ sites.map (address p.entry) ∧ (region p.entry 196).Contains e.pc ∧
      AllowsRead .linuxRV p e.read ∧ AllowsWrite p e.write := by
  rw [pc]
  obtain ⟨j, hj, eq⟩ := List.mem_map.mp inside
  have limit := List.mem_range.mp hj
  have max : i < 196 := by omega
  exact ⟨List.mem_map.mpr ⟨_, inside, rfl⟩,
    address_inside p.entry 196 i h.codeValid max, read, write⟩

private theorem plainSafe (p : Public) (h : EntryGeometry .linuxRV p) {i : Nat} (hi : i ∈ sites) :
    TraceSafe p [event p.entry i] := by
  intro e he
  have e' : e = event p.entry i := List.mem_singleton.mp he
  subst e
  exact siteSafe h hi rfl trivial trivial

private theorem stateReadSafe (p : Public) (h : EntryGeometry .linuxRV p)
    {i j n : Nat} (hi : i ∈ sites) (hj : j + n ≤ 32) (hn : 0 < n) :
    TraceSafe p [⟨address p.entry i, some (address p.buffer j, n), none⟩] := by
  intro e he
  have eq := List.mem_singleton.mp he
  subst e
  exact siteSafe h hi rfl (.inl (access_inside _ _ _ _ h.stateValid hn hj)) trivial

private theorem constantReadSafe (p : Public) (h : EntryGeometry .linuxRV p)
    {i j : Nat} (hi : i ∈ sites) (hj : j < 64) :
    TraceSafe p [⟨address p.entry i, some (address p.entry (halfOffset + j), 1), none⟩] := by
  intro e he
  have eq := List.mem_singleton.mp he
  subst e
  have a : address p.entry (halfOffset + j) = address (address p.entry halfOffset) j :=
    (nextAddress _ _ _).symm
  refine siteSafe h hi rfl (Or.inr (Or.inr ?_)) trivial
  rw [a]
  exact access_inside _ _ _ _ h.constantValid (by decide) (by change j + 1 ≤ 64; omega)

private theorem stateWriteSafe (p : Public) (h : EntryGeometry .linuxRV p)
    {i j : Nat} (hi : i ∈ sites) (hj : j < 32) :
    TraceSafe p [⟨address p.entry i, none, some (address p.buffer j, 1)⟩] := by
  intro e he
  have eq := List.mem_singleton.mp he
  subst e
  exact siteSafe h hi rfl trivial (access_inside _ _ _ _ h.stateValid (by decide) (by omega))

private theorem prefixSafe (p : Public) (h : EntryGeometry .linuxRV p) :
    TraceSafe p (prefixEvents p) := by
  have loads : TraceSafe p ((List.range 4).map fun i =>
      ⟨address p.entry (4 * i), some (address p.buffer (8 * i), 8), none⟩) := by
    intro e he
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp he
    have h4 := List.mem_range.mp hi
    have site : 4 * i ∈ sites := List.mem_map.mpr ⟨i, List.mem_range.mpr (by omega), rfl⟩
    exact stateReadSafe p h (j := 8 * i) site (by omega) (by decide : 0 < 8) _ (by simp)
  exact loads.append ((plainSafe p h (by decide : 16 ∈ sites)).append
    ((plainSafe p h (by decide : 20 ∈ sites)).append (plainSafe p h (by decide : 24 ∈ sites))))

private theorem compareEventsSafe (p : Public) (h : EntryGeometry .linuxRV p) (c : Comparison)
    (i : Nat) (hi : i < 32) : TraceSafe p (cmpEvents p c i) := by
  have pr : c.strength + i < 64 := by cases c <;> simp [Comparison.strength] <;> omega
  have table : TraceSafe p [⟨address p.entry (c.head + 16),
      some (address p.entry (halfOffset + c.strength + i), 1), none⟩] := by
    simpa only [Nat.add_assoc] using constantReadSafe p h (i := c.head + 16)
      (j := c.strength + i) (by cases c <;> decide) pr
  exact (plainSafe p h (i := c.head) (by cases c <;> decide)).append
    ((plainSafe p h (i := c.head + 4) (by cases c <;> decide)).append
    ((stateReadSafe p h (i := c.head + 8) (j := i) (n := 1) (by cases c <;> decide)
      (by omega) (by decide)).append
    ((plainSafe p h (i := c.head + 12) (by cases c <;> decide)).append
    (table.append (plainSafe p h (i := c.head + 20) (by cases c <;> decide))))))


private theorem moreSafe (p : Public) (h : EntryGeometry .linuxRV p) (c : Comparison) :
    TraceSafe p (cmpMore p c) := by
  cases c
  · exact (plainSafe p h (by decide : 72 ∈ sites)).append
      ((plainSafe p h (by decide : 76 ∈ sites)).append
        ((plainSafe p h (by decide : 80 ∈ sites)).append (plainSafe p h (by decide : 44 ∈ sites))))
  · exact (plainSafe p h (by decide : 120 ∈ sites)).append
      ((plainSafe p h (by decide : 124 ∈ sites)).append (plainSafe p h (by decide : 128 ∈ sites)))

private theorem compareSafe (p : Public) (h : EntryGeometry .linuxRV p) (c : Comparison)
    (n i : Nat) (bound : i + n ≤ 32) : TraceSafe p (compareTrace p c i n) := by
  induction n generalizing i with
  | zero => exact plainSafe p h (by cases c <;> decide)
  | succ n ih =>
    rw [compareTrace]
    have base := compareEventsSafe p h c i (by omega)
    split
    · exact base
    split
    · exact base.append (plainSafe p h (by cases c <;> decide))
    exact (base.append (moreSafe p h c)).append (ih (i + 1) (by omega))

private theorem subtractionSafe (p : Public) (h : EntryGeometry .linuxRV p) (n : Nat)
    (bound : n ≤ 32) : TraceSafe p (subtractTrace p n) := by
  induction n with
  | zero => simp [TraceSafe, subtractTrace]
  | succ i ih =>
    have hi : i < 32 := by omega
    have table : TraceSafe p [⟨address p.entry 152, some (address p.entry (orderOffset + i), 1), none⟩] := by
      simpa [orderOffset, halfOffset, ← Nat.add_assoc] using
        constantReadSafe p h (i := 152) (j := 32 + i) (by decide) (by omega)
    have step : TraceSafe p (subtractionEvents p i) :=
      (plainSafe p h (by decide : 140 ∈ sites)).append
      ((stateReadSafe p h (i := 144) (j := i) (n := 1) (by decide) (by omega) (by decide)).append
      ((plainSafe p h (by decide : 148 ∈ sites)).append
      ((table).append
      ((plainSafe p h (by decide : 156 ∈ sites)).append
      ((plainSafe p h (by decide : 160 ∈ sites)).append
      ((plainSafe p h (by decide : 164 ∈ sites)).append
      ((stateWriteSafe p h (i := 168) (j := i) (by decide) hi).append
      ((plainSafe p h (by decide : 172 ∈ sites)).append
      ((plainSafe p h (by decide : 176 ∈ sites)))))))))))
    exact step.append (ih (by omega))

private theorem setupSafe (p : Public) (h : EntryGeometry .linuxRV p) (c : Comparison) :
    TraceSafe p (setupEvents p c) := by
  cases c
  · exact (plainSafe p h (by decide : 32 ∈ sites)).append ((plainSafe p h (by decide : 36 ∈ sites)).append
      ((plainSafe p h (by decide : 40 ∈ sites)).append (plainSafe p h (by decide : 44 ∈ sites))))
  · exact (plainSafe p h (by decide : 84 ∈ sites)).append
      ((plainSafe p h (by decide : 88 ∈ sites)).append (plainSafe p h (by decide : 92 ∈ sites)))

private theorem finishSafe (p : Public) (h : EntryGeometry .linuxRV p) (ok : Bool) :
    TraceSafe p (finishEvents p ok) :=
  (plainSafe p h (by cases ok <;> decide)).append (plainSafe p h (by cases ok <;> decide))

theorem routeSafe (p : Public) (h : EntryGeometry .linuxRV p) : TraceSafe p (traceRoute p) := by
  simp only [traceRoute]
  refine ((prefixSafe p h).append (plainSafe p h (by decide : 28 ∈ sites))).append ?_
  split
  · exact finishSafe p h false
  refine ((setupSafe p h .half).append (compareSafe p h .half 32 0 (by decide))).append ?_
  split
  · exact finishSafe p h true
  refine ((setupSafe p h .order).append (compareSafe p h .order 32 0 (by decide))).append ?_
  split
  · exact (((plainSafe p h (by decide : 132 ∈ sites)).append
      (plainSafe p h (by decide : 136 ∈ sites))).append
      (subtractionSafe p h 32 (by decide))).append (finishSafe p h true)
  · exact finishSafe p h false

theorem routeBound (p : Public) : (traceRoute p).length ≤ registered.bound := by
  have hc := compareTrace_length p .half 32 0
  have ho := compareTrace_length p .order 32 0
  have hs := subtractTrace_length p 32
  change _ ≤ 32 + 32 * 10 + 32 * 9 + 32 * 10
  simp only [traceRoute]
  split <;> (try split) <;> (try split) <;>
    simp [prefixEvents, setupEvents, Comparison.setup, finishEvents, subSetupEvents, hs] at * <;> omega

end Quic.LowS.RISCV64
