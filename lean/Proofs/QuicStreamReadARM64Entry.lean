import Proofs.QuicStreamReadARM64State
import Proofs.QuicStreamReadGeometry

namespace Quic.StreamRead.ARM64

open Arm64 Quic.Baseline Quic.Put24.Contract
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

instance (r : Request) : Decidable (destinationFits r) := by
  unfold destinationFits
  infer_instance

theorem Loaded.ready {os : OS} {l : Load os.profile} {s : State} (h : Loaded os l s) :
    Ready l.actualEntry (continuation l) s.cpu := by
  refine ⟨h.image, h.live, ?_⟩
  intro i eq
  apply h.geometry.resume
  have bound : 4 * i.val + 4 ≤ 264 := by have hi := i.isLt; change i.val < 66 at hi; omega
  apply Within.contains _ (show 0 < 4 by decide)
  change Within (codeRegion os.profile (key l s)) (continuation l) 4
  rw [← eq]
  have valid := h.geometry.validReads (codeRegion os.profile (key l s)) (by simp [readLoans])
  have size : (codeRegion os.profile (key l s)).size = 264 := by cases os <;> rfl
  have within := address_within _ valid (4 * i.val) 4 (by decide) (by rwa [size])
  exact within

theorem Loaded.capacityRead {os : OS} {l : Load os.profile} {s : State} (h : Loaded os l s) :
    s.cpu.mem.canRead (reg s.cpu 3 + 16) 8 = true ∧
    s.cpu.mem.canRead (reg s.cpu 3 + 8) 8 = true ∧
    s.cpu.mem.canRead (reg s.cpu 2 + 8) 8 = true := by
  let k := key l s
  have ext : extentsRegion k ∈ dataLoans os.profile k := by simp [dataLoans]
  have req : requestRegion k ∈ dataLoans os.profile k := by simp [dataLoans]
  have ve := h.geometry.validReads _ (List.mem_cons_of_mem _ ext)
  have vr := h.geometry.validReads _ (List.mem_cons_of_mem _ req)
  exact ⟨h.read _ ext _ _ (Or.inl rfl) (address_within _ ve 16 8 (by decide) (show 16 + 8 ≤ 24 by decide)),
    h.read _ ext _ _ (Or.inl rfl) (address_within _ ve 8 8 (by decide) (show 8 + 8 ≤ 24 by decide)),
    h.read _ req _ _ (Or.inl rfl) (address_within _ vr 8 8 (by decide) (show 8 + 8 ≤ 16 by decide))⟩

theorem fits_capacity (s : CPU) (r : Request)
    (start : r.destinationStart = (dstStart s).toNat)
    (extent : r.destinationExtent = (dstExtent s).toNat)
    (count : r.count = (requested s).toNat) :
    destinationFits r ↔ dstStart s ≤ dstExtent s ∧ requested s ≤ dstExtent s - dstStart s := by
  unfold destinationFits
  rw [start, extent, count]
  constructor
  · intro h
    have ordered : dstStart s ≤ dstExtent s := by
      change (dstStart s).toNat ≤ (dstExtent s).toNat
      omega
    refine ⟨ordered, ?_⟩
    change (requested s).toNat ≤ (dstExtent s - dstStart s).toNat
    rw [BitVec.toNat_sub_of_le ordered]
    omega
  · rintro ⟨ordered, room⟩
    change (requested s).toNat ≤ (dstExtent s - dstStart s).toNat at room
    rw [BitVec.toNat_sub_of_le ordered] at room
    change (dstStart s).toNat ≤ (dstExtent s).toNat at ordered
    omega

theorem capacityExit (base : Address) (s : CPU)
    (terminal : ¬ (dstStart s ≤ dstExtent s ∧ requested s ≤ dstExtent s - dstStart s) ∨
      requested s = 0#64) :
    (afterCapacity base s).pc =
      site base (if dstStart s ≤ dstExtent s ∧ requested s ≤ dstExtent s - dstStart s then 64 else 62) := by
  unfold afterCapacity
  by_cases a : dstExtent s < dstStart s
  · rw [if_pos a, if_neg (fun ok => BitVec.not_le.mpr a ok.1)]
    rfl
  · rw [if_neg a]
    by_cases b : dstExtent s - dstStart s < requested s
    · rw [if_pos b, if_neg (fun ok => BitVec.not_le.mpr b ok.2)]
      rfl
    · have ok := And.intro (BitVec.not_lt.mp a) (BitVec.not_lt.mp b)
      have zero := terminal.resolve_left (fun bad => bad ok)
      rw [if_neg b, if_pos ok, if_pos zero]
      rfl

theorem capacityContinue (base : Address) (s : CPU)
    (order : dstStart s ≤ dstExtent s) (room : requested s ≤ dstExtent s - dstStart s)
    (nonempty : requested s ≠ 0#64) :
    let t := afterCapacity base s
    t.pc = site base 8 ∧ reg t 0 = reg s 0 ∧ reg t 1 = reg s 1 ∧
    reg t 2 = reg s 2 ∧ reg t 3 = reg s 3 ∧ reg t 4 = reg s 4 ∧
    reg t 5 = dstStart s ∧ reg t 6 = requested s := by
  dsimp only [afterCapacity]
  rw [if_neg (BitVec.not_lt.mpr order), if_neg (BitVec.not_lt.mpr room), if_neg nonempty]
  simp [advanceTo] <;> rfl

theorem Loaded.setupRead {os : OS} {l : Load os.profile} {s : State}
    (h : Loaded os l s) {t : CPU} (memory : t.mem = s.cpu.mem)
    (stream : reg t 0 = reg s.cpu 0) (request : reg t 2 = reg s.cpu 2)
    (extent : reg t 3 = reg s.cpu 3) :
    SetupReads t := by
  let k := key l s
  have ext : extentsRegion k ∈ dataLoans os.profile k := by simp [dataLoans]
  have req : requestRegion k ∈ dataLoans os.profile k := by simp [dataLoans]
  have st : streamRegion k ∈ dataLoans os.profile k := by simp [dataLoans]
  have ve := h.geometry.validReads _ (List.mem_cons_of_mem _ ext)
  have vr := h.geometry.validReads _ (List.mem_cons_of_mem _ req)
  have vs := h.geometry.validReads _ (List.mem_cons_of_mem _ st)
  constructor
  · rw [memory, extent]
    simpa using h.read _ ext _ _ (Or.inl rfl)
      (address_within _ ve 0 8 (by decide) (show 0 + 8 ≤ 24 by decide))
  · rw [memory, request]
    simpa using h.read _ req _ _ (Or.inl rfl)
      (address_within _ vr 0 8 (by decide) (show 0 + 8 ≤ 16 by decide))
  · rw [memory, stream]
    exact h.read _ st _ _ (Or.inl rfl)
      (address_within _ vs 96 8 (by decide) (show 96 + 8 ≤ 352 by decide))
  · rw [memory, stream]
    exact h.read _ st _ _ (Or.inl rfl)
      (address_within _ vs 88 8 (by decide) (show 88 + 8 ≤ 352 by decide))
  · rw [memory, stream]
    exact h.read _ st _ _ (Or.inl rfl)
      (address_within _ vs 72 8 (by decide) (show 72 + 8 ≤ 352 by decide))

def SetupChecks (s : CPU) : Prop :=
  queueEnd s >>> 62 = 0#64 ∧ inputOffset s ≤ queueEnd s ∧
  reg s 6 ≤ available s ∧ queueStart s ≤ inputOffset s ∧
  queued s ≤ outerExtent s ∧ 16#64 ≤ outerExtent s

theorem setupContinue (base : Address) (s : CPU) (checks : SetupChecks s) :
    let t := afterSetup base s
    t.pc = site base 28 ∧ reg t 0 = queued s ∧ reg t 1 = reg s 1 ∧
    reg t 3 = outerExtent s - 16 ∧ reg t 4 = reg s 4 + reg s 5 ∧
    reg t 5 = skipBytes s ∧ reg t 6 = reg s 6 ∧ reg t 7 = queueLink s := by
  rcases checks with ⟨top, offset, count, start, budget, extent⟩
  dsimp only [afterSetup]
  rw [if_neg (not_not_intro top), if_neg (BitVec.not_lt.mpr offset),
    if_neg (BitVec.not_lt.mpr count), if_neg (BitVec.not_lt.mpr start),
    if_neg (BitVec.not_lt.mpr budget), if_neg (BitVec.not_lt.mpr extent)]
  simp [setupArena, setupBudget, setupSkip, setupRequested, setupAvailable, setupDest, skipBytes]

theorem setupReject (base : Address) (s : CPU) (checks : ¬ SetupChecks s) :
    (afterSetup base s).pc = site base 60 := by
  unfold SetupChecks at checks
  unfold afterSetup
  split
  · rfl
  rename_i top
  split
  · rfl
  rename_i offset
  split
  · rfl
  rename_i count
  split
  · rfl
  rename_i start
  split
  · rfl
  rename_i budget
  split
  · rfl
  rename_i extent
  exact False.elim (checks ⟨Classical.not_not.mp top, BitVec.not_lt.mp offset,
    BitVec.not_lt.mp count, BitVec.not_lt.mp start, BitVec.not_lt.mp budget, BitVec.not_lt.mp extent⟩)

theorem Loaded.runCapacityExit {os : OS} {l : Load os.profile} {s : State}
    (h : Loaded os l s)
    (early : ¬ destinationFits (key l s).values ∨ (key l s).values.count = 0) :
    ∃ es t, (machine os).run l s es t ∧ (machine os).abi l s t ∧
      StatusAgrees (machine os) (key l s) s t ∧ t.cpu.mem = s.cpu.mem ∧
      es = capacityTrace l.actualEntry s.cpu ++
        (if destinationFits (key l s).values then [idle l.actualEntry 64, idle l.actualEntry 65]
          else [idle l.actualEntry 62, idle l.actualEntry 63]) := by
  let base := l.actualEntry
  let resume := continuation l
  let initial := s.cpu
  let middle := afterCapacity base initial
  let fit := dstStart initial ≤ ARM64.dstExtent initial ∧
    requested initial ≤ ARM64.dstExtent initial - dstStart initial
  let exit := if fit then 64 else 62
  let t := {s with cpu := statusTail resume exit middle}
  have cap : destinationFits (key l s).values ↔ fit := fits_capacity _ _ rfl rfl rfl
  have stop : ¬ fit ∨ requested initial = 0#64 := by
    rcases early with bad | empty
    · exact Or.inl (fun ok => bad (cap.mpr ok))
    · exact Or.inr (BitVec.eq_of_toNat_eq empty)
  have branch : middle.pc = site base exit := capacityExit _ _ stop
  have choices : exit = 60 ∨ exit = 62 ∨ exit = 64 := by
    by_cases q : fit <;> simp [exit, q]
  obtain ⟨a,b,c⟩ := h.capacityRead
  have beginWalk := capacityWalk h.ready (show initial.pc = site base 0 by simpa [site] using h.pc) a b c
  have mid := capacityReadOnly base initial
  have tailWalk := returnAt choices (mid.ready h.ready) branch (mid.core.link.trans h.link)
  have preservation := mid.trans (statusTailReadOnly resume exit middle)
  have term : t.cpu.pc = resume := rfl
  have live : t.cpu.status = .Running := (preservation.ready h.ready).live
  refine ⟨_, t, ⟨(beginWalk.append tailWalk).execute term live, rfl⟩, ?_, ?_, preservation.memory, ?_⟩
  · exact ⟨term, live, congrArg (·.sp) preservation.core.2, preservation.core.1, preservation.core.2,
      congrArg (·.perm) preservation.memory, rfl⟩
  · change reg t.cpu 0 = (result (machine os) (key l s) s).status.toBitVec
    change reg (statusTail resume exit middle) 0 = _
    rw [statusTailResult]
    by_cases ok : fit
    · have zero := stop.resolve_left (fun bad => bad ok)
      have count : (key l s).values.count = 0 := congrArg BitVec.toNat zero
      have room := cap.mpr ok
      unfold destinationFits at room
      have order : ¬ (key l s).values.destinationExtent < (key l s).values.destinationStart := by omega
      simp [exit, ok, result, reference, order, count, Result.status]
    · have bad : ¬ destinationFits (key l s).values := fun yes => ok (cap.mp yes)
      unfold destinationFits at bad
      simp [exit, ok, result, reference, Nat.lt_of_not_ge bad, Result.status]
  · by_cases ok : fit
    · have x : exit = 64 := if_pos ok
      rw [x, if_pos (cap.mpr ok)]
    · have x : exit = 62 := if_neg ok
      rw [x, if_neg (fun yes => ok (cap.mp yes))]

end Quic.StreamRead.ARM64
