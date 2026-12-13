import Proofs.QuicStreamReadARM64ChunkCopy

namespace Quic.StreamRead.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract
set_option maxRecDepth 4096
set_option maxHeartbeats 8000000

def Events (os : OS) (k : Public) (es : List Access) : Prop :=
  ∀ e ∈ es, Safe os.profile k e

theorem Events.append {os : OS} {k : Public} {es fs : List Access}
    (h : Events os k es) (h' : Events os k fs) : Events os k (es ++ fs) := by
  intro e mem
  exact (List.mem_append.mp mem).elim (h e) (h' e)

theorem codeWithin {os : OS} {k : Public} (geometry : Geometry os.profile k)
    (i : Nat) (siteBound : i < 66) :
    Within (codeRegion os.profile k) (site k.entry i) 4 := by
  have valid := geometry.validReads (codeRegion os.profile k) (by simp [readLoans])
  have size : (codeRegion os.profile k).size = 264 := by cases os <;> rfl
  exact address_within _ valid (4*i) 4 (by decide) (by rw [size]; omega)

theorem safeIdle {os : OS} {k : Public} (geometry : Geometry os.profile k)
    {i : Nat} (bound : i < 66) : Safe os.profile k (idle k.entry i) :=
  by
    unfold Safe
    refine ⟨show 0 < 4 by decide, codeWithin geometry i bound, ?_, ?_⟩ <;>
      (intro _ _ e; cases e)

theorem safeRead {os : OS} {k : Public} (geometry : Geometry os.profile k)
    {i w : Nat} {a : Address} {r : Region} (bound : i < 66)
    (size : 0 < w) (loan : r ∈ dataLoans os.profile k) (inside : Within r a w) :
    Safe os.profile k (readWidth k.entry i a w) := by
  unfold Safe
  refine ⟨show 0 < 4 by decide, codeWithin geometry i bound, ?_, ?_⟩
  · intro b z eq
    cases eq
    exact ⟨size, r, loan, inside⟩
  · intro _ _ e
    cases e

theorem safeWrite {os : OS} {k : Public} (geometry : Geometry os.profile k)
    {i : Nat} {a : Address} (bound : i < 66) (inside : Within (destination k) a 1) :
    Safe os.profile k (writeWidth k.entry i a 1) := by
  unfold Safe
  refine ⟨show 0 < 4 by decide, codeWithin geometry i bound, ?_, ?_⟩
  · intro _ _ e
    cases e
  · intro b z eq
    cases eq
    exact ⟨rfl, inside⟩

theorem Walk.ordinary {base stop : Address} {es : List Access} {s t : CPU}
    (walk : Walk base stop es s t) :
    ∀ e ∈ es, e.width = 4 ∧ ∃ i < words.length, e.pc = site base i := by
  induction walk with
  | nil => simp
  | @cons s _ _ i es pc _ _ _ _ _ ih =>
    intro e he
    rcases List.mem_cons.mp he with rfl | mem
    · refine ⟨?_, i, i.isLt, ?_⟩ <;>
        cases instructions[i.val]'(by exact i.isLt) <;> simp [observe, pc]
    · exact ih e mem

theorem copyTraceSafe {os : OS} {k : Public} (geometry : Geometry os.profile k)
    (fits : destinationFits k.values) (src dst n requested : Nat)
    (source : src + n ≤ k.values.arenaExtent) (target : dst + n ≤ k.values.count) :
    Events os k (copyTrace k.entry (address k.arena src) (address (destination k).base dst) requested n) ∧
    (copyTrace k.entry (address k.arena src) (address (destination k).base dst) requested n).length ≤ 8*n := by
  induction n generalizing src dst requested with
  | zero => simp [Events, copyTrace]
  | succ n ih =>
    have a1 : address k.arena src + 1 = address k.arena (src+1) := address_add _ _ _
    have a2 : address (destination k).base dst + 1 = address (destination k).base (dst+1) :=
      address_add _ _ _
    have ⟨tail, bound⟩ := ih (src+1) (dst+1) (requested-1) (by omega) (by omega)
    have arena : arenaRegion k ∈ dataLoans os.profile k := by simp [dataLoans]
    have reads := safeRead geometry (i := 47) (by decide) (by decide : 0 < 1) arena
      (arenaByte geometry (show src < k.values.arenaExtent by omega))
    have writes := safeWrite geometry (i := 48) (by decide)
      (fits_output_address geometry fits (show dst < k.values.count by omega))
    have byteBlock : Events os k
        (byteTrace k.entry (address k.arena src) (address (destination k).base dst) (requested == 1)) := by
      unfold byteTrace
      split <;> simp only [List.append_nil, List.cons_append, List.nil_append, Events, List.forall_mem_cons]
      all_goals
        repeat' first
          | assumption
          | exact safeIdle geometry (by decide)
          | apply And.intro
          | simp
    rw [copyTrace, a1, a2]
    refine ⟨byteBlock.append tail, ?_⟩
    rw [List.length_append]
    have len : (byteTrace k.entry (address k.arena src) (address (destination k).base dst)
        (requested == 1)).length ≤ 8 := by
      unfold byteTrace
      split
      · exact (show 6 ≤ 8 by decide)
      · exact (show 8 ≤ 8 by decide)
    omega

theorem safeReadAt {os : OS} {k : Public} (geometry : Geometry os.profile k)
    {i : Nat} {a : Address} {r : Region} (bound : i < 66)
    (loan : r ∈ dataLoans os.profile k) (inside : Within r a 8) :
    Safe os.profile k (readAt k.entry i a) :=
  safeRead geometry bound (by decide) loan inside

theorem safeIdleTrace {os : OS} {k : Public} (geometry : Geometry os.profile k)
    {is : List Nat} (bound : ∀ i ∈ is, i < 66) : Events os k (is.map (idle k.entry)) := by
  intro e he
  obtain ⟨i, inside, rfl⟩ := List.mem_map.mp he
  exact safeIdle geometry (bound _ inside)

theorem capacityEvents {os : OS} {k : Public} {s : CPU} (geometry : Geometry os.profile k)
    (ext : reg s 3 = k.extents) (req : reg s 2 = k.request) :
    Events os k (capacityTrace k.entry s) ∧ (capacityTrace k.entry s).length ≤ 8 := by
  have extLoan : extentsRegion k ∈ dataLoans os.profile k := by simp [dataLoans]
  have reqLoan : requestRegion k ∈ dataLoans os.profile k := by simp [dataLoans]
  have ve := geometry.validReads _ (List.mem_cons_of_mem _ extLoan)
  have vr := geometry.validReads _ (List.mem_cons_of_mem _ reqLoan)
  have a := safeReadAt geometry (i := 0) (by decide) extLoan
    (address_within _ ve 16 8 (by decide) (show 16 + 8 ≤ 24 by decide))
  have b := safeReadAt geometry (i := 1) (by decide) extLoan
    (address_within _ ve 8 8 (by decide) (show 8 + 8 ≤ 24 by decide))
  have c := safeReadAt geometry (i := 4) (by decide) reqLoan
    (address_within _ vr 8 8 (by decide) (show 8 + 8 ≤ 16 by decide))
  unfold capacityTrace
  rw [ext, req]
  split <;> try split
  all_goals
    simp only [List.append_nil, List.cons_append, List.nil_append, List.length_cons, List.length_nil,
      Events, List.forall_mem_cons]
    repeat' first
      | assumption
      | exact safeIdle geometry (by decide)
      | apply And.intro
      | decide
      | intro x hx; cases hx

theorem setupEvents {os : OS} {k : Public} {s : CPU} (geometry : Geometry os.profile k)
    (ext : reg s 3 = k.extents) (req : reg s 2 = k.request) (stream : reg s 0 = k.stream) :
    Events os k (setupTrace k.entry s) ∧ (setupTrace k.entry s).length ≤ 20 := by
  have extLoan : extentsRegion k ∈ dataLoans os.profile k := by simp [dataLoans]
  have reqLoan : requestRegion k ∈ dataLoans os.profile k := by simp [dataLoans]
  have streamLoan : streamRegion k ∈ dataLoans os.profile k := by simp [dataLoans]
  have ve := geometry.validReads _ (List.mem_cons_of_mem _ extLoan)
  have vr := geometry.validReads _ (List.mem_cons_of_mem _ reqLoan)
  have vs := geometry.validReads _ (List.mem_cons_of_mem _ streamLoan)
  have a : Safe os.profile k (readAt k.entry 9 k.request) :=
    safeReadAt geometry (by decide) reqLoan (by simpa using
      (address_within _ vr 0 8 (by decide) (show 0 + 8 ≤ 16 by decide)))
  have b : Safe os.profile k (readAt k.entry 10 k.extents) :=
    safeReadAt geometry (by decide) extLoan (by simpa using
      (address_within _ ve 0 8 (by decide) (show 0 + 8 ≤ 24 by decide)))
  have c := safeReadAt geometry (i := 11) (by decide) streamLoan
    (address_within _ vs 96 8 (by decide) (show 96 + 8 ≤ 352 by decide))
  have d := safeReadAt geometry (i := 18) (by decide) streamLoan
    (address_within _ vs 88 8 (by decide) (show 88 + 8 ≤ 352 by decide))
  have e := safeReadAt geometry (i := 26) (by decide) streamLoan
    (address_within _ vs 72 8 (by decide) (show 72 + 8 ≤ 352 by decide))
  unfold setupTrace
  rw [ext,req,stream]
  split
  · simp only [List.append_nil, List.length_cons, List.length_nil, Events, List.forall_mem_cons]
    repeat' first | assumption | exact safeIdle geometry (by decide) | apply And.intro | decide | intro x hx; cases hx
  split
  · simp only [List.append_nil, List.cons_append, List.nil_append, List.length_cons,
      List.length_nil, Events, List.forall_mem_cons]
    repeat' first | assumption | exact safeIdle geometry (by decide) | apply And.intro | decide | intro x hx; cases hx
  split
  · simp only [List.append_nil, List.cons_append, List.nil_append, List.length_cons,
      List.length_nil, Events, List.forall_mem_cons]
    repeat' first | assumption | exact safeIdle geometry (by decide) | apply And.intro | decide | intro x hx; cases hx
  split
  · simp only [List.append_nil, List.cons_append, List.nil_append, List.length_cons,
      List.length_nil, Events, List.forall_mem_cons]
    repeat' first | assumption | exact safeIdle geometry (by decide) | apply And.intro | decide | intro x hx; cases hx
  split
  · simp only [List.append_nil, List.cons_append, List.nil_append, List.length_cons,
      List.length_nil, Events, List.forall_mem_cons]
    repeat' first | assumption | exact safeIdle geometry (by decide) | apply And.intro | decide | intro x hx; cases hx
  split <;> simp only [List.append_nil, List.cons_append, List.nil_append, List.length_cons,
    List.length_nil, Events, List.forall_mem_cons]
  all_goals repeat' first | assumption | exact safeIdle geometry (by decide) | apply And.intro | decide | intro x hx; cases hx

theorem selectionEvents {os : OS} {k : Public} (geometry : Geometry os.profile k) (s : CPU) :
    Events os k (selectionTrace k.entry s) ∧ (selectionTrace k.entry s).length ≤ 6 := by
  unfold selectionTrace
  split
  · simp only [List.cons_append, List.nil_append, List.length_cons, List.length_nil, Events,
      List.forall_mem_cons]
    repeat' first | exact safeIdle geometry (by decide) | apply And.intro | decide | intro x hx; cases hx
  split <;> simp only [List.append_nil, List.cons_append, List.nil_append, List.length_cons,
    List.length_nil, Events, List.forall_mem_cons]
  all_goals repeat' first | exact safeIdle geometry (by decide) | apply And.intro | decide | intro x hx; cases hx

end Quic.StreamRead.ARM64
