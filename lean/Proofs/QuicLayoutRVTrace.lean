import Proofs.QuicLayoutRVPath
import Proofs.QuicLayoutRVPublish
import Proofs.QuicLayoutRVExits

noncomputable section

namespace Quic.Layout.RISCV64

open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM Quic.Put24.Contract Registered

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

attribute [local irreducible] readWord byteAt word

def successTrace (c : Context) : List Observation :=
  arithmeticSites.map (plain c) ++ (storeTrace c ++ [plain c 81, plain c 82])

def canonicalTrace (c : Context) : List Observation :=
  extentTrace c true ++
    if (key c).outputExtent < resultSize then [plain c 83, plain c 84]
    else extentTrace c false ++
      if (key c).configExtent < configPrefix then [plain c 85, plain c 86]
      else checksTrace c ++
        if valid (cfg c) then successTrace c else [plain c 85, plain c 86]

theorem trace_public {c d : Context} (same : key c = key d) : canonicalTrace c = canonicalTrace d := by
  have pc : c.pc = d.pc := congrArg Registered.Public.entry same
  have ptr : c.extentPtr = d.extentPtr := congrArg Registered.Public.extentBase same
  have output : c.outputPtr = d.outputPtr := congrArg Registered.Public.outputBase same
  have quiet : plain c = plain d := by
    funext i
    simp only [plain, certifiedObservation, addressAt, pc]
  have extent (b : Bool) : extentTrace c b = extentTrace d b := by
    simp only [extentTrace, quiet, ptr, readEvent, certifiedObservation, addressAt, pc]
  have success : successTrace c = successTrace d := by
    simp only [successTrace, quiet, storeTrace, writeEvent, certifiedObservation, addressAt, pc, output]
  unfold canonicalTrace
  rw [← same, extent, extent, quiet, success]
  split
  · rfl
  next room =>
    split
    · rfl
    next input =>
      obtain ⟨trace, eq⟩ := sameChecks same (Nat.le_of_not_gt room) (Nat.le_of_not_gt input)
      rw [trace, eq]

private def Bounded (l : Load .linuxRV) (s : State) (xs : List Observation) (n : Nat) : Prop :=
  xs.length ≤ n ∧ ∀ o ∈ xs, SafeObservation l s o

private theorem Bounded.join {l : Load .linuxRV} {s : State} {xs ys : List Observation} {m n : Nat}
    (x : Bounded l s xs m) (y : Bounded l s ys n) :
    Bounded l s (xs ++ ys) (m+n) := by
  refine ⟨by rw [List.length_append]; exact Nat.add_le_add x.1 y.1, ?_⟩
  intro o member
  exact (List.mem_append.mp member).elim (x.2 o) (y.2 o)

private theorem Bounded.grow {l : Load .linuxRV} {s : State} {xs : List Observation} {m n : Nat}
    (x : Bounded l s xs m) (le : m ≤ n) : Bounded l s xs n :=
  ⟨Nat.le_trans x.1 le, x.2⟩

private theorem pairSafe {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (i j : SiteIndex) : Bounded load entry [plain entry.context i, plain entry.context j] 2 := by
  refine ⟨Nat.le_refl _, ?_⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨safeSilent h _ (siteBound i), safeSilent h _ (siteBound j)⟩

private theorem extentSafe {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (out : Bool) : Bounded load entry (extentTrace entry.context out) 3 := by
  cases out
  · refine ⟨Nat.le_refl _, ?_⟩
    simp only [extentTrace, Bool.false_eq_true, if_false, List.forall_mem_cons,
      List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨safeExtent h _ (siteBound 3) 0 (Or.inl rfl), safeSilent h _ (siteBound 4),
      safeSilent h _ (siteBound 5)⟩
  · refine ⟨Nat.le_refl _, ?_⟩
    simp only [extentTrace, if_true, List.forall_mem_cons,
      List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨safeExtent h _ (siteBound 0) 8 (Or.inr rfl), safeSilent h _ (siteBound 1),
      safeSilent h _ (siteBound 2)⟩

private theorem successSafe {entry : State} {load : Load .linuxRV} (h : Entry load entry)
    (room : resultSize ≤ (key entry.context).outputExtent) :
    Bounded load entry (successTrace entry.context) 19 := by
  have arithmetic : Bounded load entry (arithmeticSites.map (plain entry.context)) 12 := by
    refine ⟨by rw [List.length_map]; decide, ?_⟩
    intro o mem
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp mem
    exact safeSilent h _ (siteBound i)
  have writes : Bounded load entry (storeTrace entry.context) 5 := by
    refine ⟨Nat.le_refl _, ?_⟩
    simp only [storeTrace, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
    exact ⟨safeStore h _ (siteBound 76) 0 (by decide) room, safeSilent h _ (siteBound 77),
      safeStore h _ (siteBound 78) 8 (by decide) room, safeStore h _ (siteBound 79) 16 (by decide) room,
      safeStore h _ (siteBound 80) 24 (by decide) room⟩
  exact arithmetic.join (writes.join (pairSafe h 81 82))

theorem trace_safe {entry : State} {load : Load .linuxRV} (h : Entry load entry) :
    (canonicalTrace entry.context).length ≤ 87 ∧
    ∀ o ∈ canonicalTrace entry.context, SafeObservation load entry o := by
  have first := extentSafe h true
  have second := extentSafe h false
  have bad := pairSafe h 85 86
  change Bounded load entry (canonicalTrace entry.context) 87
  unfold canonicalTrace
  split
  · exact (first.join (pairSafe h 83 84)).grow (by decide)
  next room =>
    split
    · exact (first.join (second.join bad)).grow (by decide)
    next input =>
      have checks : Bounded load entry (checksTrace entry.context) 58 :=
        checksSafe h (Nat.le_of_not_gt input)
      split
      · exact (first.join (second.join (checks.join (successSafe h (Nat.le_of_not_gt room))))).grow (by decide)
      · exact (first.join (second.join (checks.join bad))).grow (by decide)

end Quic.Layout.RISCV64
