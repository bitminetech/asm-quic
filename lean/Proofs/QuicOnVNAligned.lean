import Expected.QuicOnVNContract

namespace Quic.OnVN

open Quic.Baseline
open Quic.Put24.Contract (Profile Load Fits Event)

theorem offsetToNat (base : Word) (i : Nat) (bound : base.toNat + i < 2^64) :
    (atOffset base i).toNat = base.toNat + i := by
  simp [atOffset, BitVec.toNat_add, Nat.mod_eq_of_lt (show i < 2^64 by omega),
    Nat.mod_eq_of_lt bound]

theorem addOffsets (base : Word) (i j : Nat) :
    atOffset (atOffset base i) j = atOffset base (i+j) := by
  simp [atOffset, BitVec.ofNat_add, BitVec.add_assoc]

theorem prefixAway (h : AlignedGeometry p k base offset accessible)
    (i : Nat) (bound : i < (alignedCode p k).size) :
    atOffset k.entry i ≠ k.returnPC := by
  intro same
  apply h.resume
  rw [← same]
  have valid : (alignedCode p k).Valid := h.valid _ (by simp [alignedShared])
  change k.entry.toNat + (alignedCode p k).size ≤ 2^64 at valid
  change k.entry.toNat ≤ (atOffset k.entry i).toNat ∧
    (atOffset k.entry i).toNat < k.entry.toNat + (alignedCode p k).size
  rw [offsetToNat _ _ (by omega)]
  omega

theorem prefixSafe (h : AlignedGeometry p k base offset accessible)
    (i n : Nat) (positive : 0 < n) (bound : i + n ≤ (alignedCode p k).size)
    (readOffset : Bool) :
    AlignedSafe p k ⟨⟨.fetch, atOffset k.entry i, n⟩,
      if readOffset then some (atOffset k.extent 8, 8) else none, none⟩ := by
  have codeValid : (alignedCode p k).Valid := h.valid _ (by simp [alignedShared])
  have extentValid : (alignedExtent k).Valid := h.valid _ (by simp [alignedShared])
  change k.entry.toNat + (alignedCode p k).size ≤ 2^64 at codeValid
  change k.extent.toNat + 16 ≤ 2^64 at extentValid
  refine ⟨rfl, positive, ?_, ?_, by simp⟩
  · change k.entry.toNat ≤ (atOffset k.entry i).toNat ∧
      (atOffset k.entry i).toNat + n ≤ k.entry.toNat + (alignedCode p k).size
    rw [offsetToNat _ _ (by omega)]
    omega
  · intro a width eq
    cases readOffset
    · simp at eq
    · simp only [if_true, Option.some.injEq, Prod.mk.injEq] at eq
      obtain ⟨rfl, rfl⟩ := eq
      right; right; left
      change k.extent.toNat ≤ (atOffset k.extent 8).toNat ∧
        (atOffset k.extent 8).toNat + 8 ≤ k.extent.toNat + 16
      rw [offsetToNat _ _ (by omega)]
      omega

theorem suffixSafe (h : AlignedGeometry p k base offset accessible)
    (old : Safe p {k with entry := atOffset k.entry (prefixLength p)} e) :
    AlignedSafe p k e := by
  have valid : (alignedCode p k).Valid := h.valid _ (by simp [alignedShared])
  change k.entry.toNat + (prefixLength p + codeLength p) ≤ 2^64 at valid
  have length : 0 < codeLength p := by cases p <;> decide
  obtain ⟨kind, positive, fetch, reads, writes⟩ := old
  refine ⟨kind, positive, ?_, ?_, writes⟩
  · change (atOffset k.entry (prefixLength p)).toNat ≤ e.fetch.address.toNat ∧
      e.fetch.address.toNat + e.fetch.width ≤
        (atOffset k.entry (prefixLength p)).toNat + codeLength p at fetch
    change k.entry.toNat ≤ e.fetch.address.toNat ∧
      e.fetch.address.toNat + e.fetch.width ≤ k.entry.toNat + (prefixLength p + codeLength p)
    rw [offsetToNat _ _ (by omega)] at fetch
    omega
  · intro a n read
    rcases reads _ _ read with wire | conn | ext | stk
    · exact Or.inl wire
    · exact Or.inr (Or.inl conn)
    · right; right; left
      exact ⟨ext.1, Nat.le_trans ext.2 (by change k.extent.toNat + 8 ≤ k.extent.toNat + 16; omega)⟩
    · exact Or.inr (Or.inr (Or.inr stk))

/-- Prove whole-call equality by composing a freshly fetched, read-only cursor
setup with the fetched scan and commit proof. -/
theorem alignedEqual {p} {body : Machine p} (old : Baseline.Equal body.Requirements)
    (prefixImage : List UInt8) (entry : Load p → body.State → Prop)
    (key : Load p → body.State → Public)
    (run : Load p → body.State → List Observation → body.State → Prop)
    (input : body.State → Word × Word)
    (prefixTrace : Public → List Observation)
    (geometry : ∀ l s, entry l s → ∃ accessible,
      AlignedGeometry p (key l s) (input s).1 (input s).2 accessible ∧
      ∃ outside, AlignedBorrowed p (key l s) (input s).1 accessible outside)
    (setupSafe : ∀ l s, entry l s → ∀ e ∈ prefixTrace (key l s), AlignedSafe p (key l s) e)
    (setupLength : ∀ pub, (prefixTrace pub).length ≤ 2)
    (compose : ∀ l s, entry l s → ∃ sub mid, body.entry sub mid ∧
      ∀ trace t, body.run sub mid trace t → run l s (prefixTrace (key l s) ++ trace) t)
    (decompose : ∀ l s trace t, entry l s → run l s trace t →
      ∃ sub mid tail, body.entry sub mid ∧ body.run sub mid tail t ∧
        trace = prefixTrace (key l s) ++ tail ∧
        body.key sub mid = {(key l s) with entry := atOffset (key l s).entry (prefixLength p)} ∧
        body.initialMemory mid = body.initialMemory s ∧
        body.expectedMemory sub mid = body.applyWrites s
          (referenceWrites (key l s).bytes (readConnection (body.read s) (key l s).conn)) ∧
        (body.returned sub mid t → body.returned l s t)) :
    Baseline.Equal ((body.WithPrefix prefixImage entry key run).AlignedRequirements input) := by
  let m := body.WithPrefix prefixImage entry key run
  have status : m.Results fun l s _ t => m.status t =
      (reference (key l s).bytes (readConnection (body.read s) (key l s).conn)).1 := by
    intro l s tr t h r
    obtain ⟨sub, mid, tail, b, steps, _, same, _, _, _⟩ := decompose l s tr t h r
    have hStatus := old.referenceStatus sub mid tail t b steps
    have zero : body.status t = 0 := hStatus
    exact zero
  have capacity : m.Results fun _ _ _ t => m.status t ≠ 1 := by
    intro l s tr t h r
    have ok := status l s tr t h r
    change body.status t = 0 at ok
    change body.status t ≠ 1
    rw [ok]
    decide
  have output : m.Results fun l s _ t => m.initialMemory t = m.expectedMemory l s := by
    intro l s tr t h r
    obtain ⟨sub, mid, tail, b, steps, _, _, _, expected, _⟩ := decompose l s tr t h r
    exact (old.referenceOutput sub mid tail t b steps).trans expected
  have rollback : m.Results fun _ s _ t => m.status t ≠ 0 → m.initialMemory t = m.initialMemory s := by
    intro l s tr t h r fail
    exact (fail (status l s tr t h r)).elim
  have commits : m.Results fun l s _ t => m.status t = 0 ∧ m.initialMemory t = m.expectedMemory l s :=
    fun l s tr t h r => ⟨status l s tr t h r, output l s tr t h r⟩
  have reads : m.Results fun l s tr _ => ∀ e ∈ tr, AlignedSafe p (key l s) e := by
    intro l s tr t h r e seen
    obtain ⟨sub, mid, tail, b, steps, eq, same, _, _, _⟩ := decompose l s tr t h r
    rw [eq, List.mem_append] at seen
    rcases seen with setup | work
    · exact setupSafe l s h e setup
    · obtain ⟨accessible, g, _⟩ := geometry l s h
      have oldReads : body.Results (fun l s tr _ => ∀ e ∈ tr, Safe p (body.key l s) e) :=
        old.memoryBounds.1
      apply suffixSafe g
      rw [← same]
      exact oldReads sub mid tail t b steps e work
  have abi : m.Results fun l s _ t => m.returned l s t := by
    intro l s tr t h r
    obtain ⟨sub, mid, tail, b, steps, _, _, _, _, returned⟩ := decompose l s tr t h r
    exact returned (old.callingConvention.2 sub mid tail t b steps)
  have bound : (∀ l s, m.entry l s → ∃ tr t, m.run l s tr t) ∧
      m.Results (fun l s tr _ => tr.length ≤ 42 + 12 * (m.key l s).bytes.length / 4) := by
    constructor
    · intro l s h
      obtain ⟨sub, mid, b, whole⟩ := compose l s h
      obtain ⟨tr, t, steps⟩ := old.terminationAndBounds.1 sub mid b
      exact ⟨prefixTrace (key l s) ++ tr, t, whole tr t steps⟩
    · intro l s tr t h r
      obtain ⟨sub, mid, tail, b, steps, eq, same, _, _, _⟩ := decompose l s tr t h r
      have length := old.terminationAndBounds.2 sub mid tail t b steps
      change tail.length ≤ 40 + 12 * (body.key sub mid).bytes.length / 4 at length
      rw [same] at length
      rw [eq, List.length_append]
      change tail.length ≤ 40 + 12 * (key l s).bytes.length / 4 at length
      change (prefixTrace (key l s)).length + tail.length ≤ 42 + 12 * (key l s).bytes.length / 4
      have setup := setupLength (key l s)
      omega
  have same : m.Pairs Eq := by
    intro l s tr t l' s' tr' t' h h' r r' eq
    obtain ⟨sub, mid, tail, b, steps, rfl, proj, _, _, _⟩ := decompose l s tr t h r
    obtain ⟨sub', mid', tail', b', steps', rfl, proj', _, _, _⟩ := decompose l' s' tr' t' h' r'
    have k : key l s = key l' s' := eq
    have pubEq : body.key sub mid = body.key sub' mid' := by rw [proj, proj', k]
    have tailEq := old.publicControlAndAddresses sub mid tail t sub' mid' tail' t'
      b b' steps steps' pubEq
    rw [tailEq, k]
  have timing (cost : Observation → Nat) : m.Pairs fun x y => (x.map cost).sum = (y.map cost).sum :=
    fun l s tr t l' s' tr' t' h h' r r' eq =>
      congrArg (fun xs => (xs.map cost).sum) (same l s tr t l' s' tr' t' h h' r r' eq)
  have interaction : m.Results fun _ _ tr _ => m.normalEvents tr :=
    fun l s tr t h r e seen => (reads l s tr t h r e seen).1
  have safe := And.intro reads geometry
  exact ⟨status, capacity, output, output, rollback, commits, safe, ⟨safe, interaction⟩,
    ⟨bound, interaction⟩, interaction, interaction, interaction, interaction, interaction,
    ⟨old.callingConvention.1, abi⟩, ⟨safe, interaction⟩, interaction, bound, ⟨bound, interaction⟩,
    commits, same, same, timing, commits, timing, interaction, ⟨rollback, interaction⟩,
    interaction, interaction⟩

end Quic.OnVN
