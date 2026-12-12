import Proofs.QuicRangesAddARM64Fetch
import Proofs.QuicRangesAddReference

namespace Quic.RangesAdd.ARM64

open Arm64 Quic.Baseline Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)
open Quic.CrxTouches.Registered (Chain)

set_option maxRecDepth 4000 in
/-- A rejected registered ARM64 request has the reference status and no writes. -/
theorem registered_invalid (os : OS) (load : Load os.profile) (s : State)
    (entered : Entered (registered os) load s)
    (invalid : let l := layout load s
      let m := memoryBytes s.mem
      let req := requestAt m l.request.toNat
      ¬ RangesRemove.supportedCapacity req.capacity ∨
        req.capacity < RangesRemove.count m l.list.toNat ∨ req.incoming.stop < req.incoming.start) :
    ∃ t trace, Runs (registered os) load s trace t ∧ trace.length ≤ 14 ∧
      (registered os).complete load s t ∧ (registered os).abi load s t ∧
      (registered os).status t = (result (registered os) load s).1.toBitVec ∧
      (registered os).after s t = (result (registered os) load s).2 := by
  obtain ⟨admitted, loans⟩ := entered
  let l := layout load s
  let m := memoryBytes s.mem
  let cap := s.mem.read64 (reg s 1 + 16)
  let n := s.mem.read8 (reg s 0)
  have requestFits : l.request.toNat + 24 ≤ 2 ^ 64 := loans.request
  have req : requestAt m l.request.toNat =
      ⟨⟨s.mem.read64 (reg s 1), s.mem.read64 (reg s 1 + 8)⟩, cap.toNat⟩ := by
    simpa [l, layout, m, cap] using requestAt_machine s.mem l.request.toNat requestFits
  have count : RangesRemove.count m l.list.toNat = n.toNat := by
    simpa [l, layout, m, n] using count_machine s.mem l.list.toNat l.list.isLt
  have disjoint (o : Word) (ho : o.toNat < 368) : l.code + o ≠ l.continuation := by
    intro eq
    apply loans.continuationCode
    have bound : o.toNat < (codeLoan l image).size := by
      change o.toNat < image.length
      rwa [show image.length = 368 by decide]
    have inCode := offset_contains (codeLoan l image) loans.code o.toNat bound
    change (codeLoan l image).Contains (l.code + BitVec.ofNat 64 o.toNat) at inCode
    simpa [eq] using inCode
  have capRead : s.mem.canRead (reg s 1 + 16) 8 = true := by
    simpa [requestLoan, layout] using admitted.params 16 8 (by change 24 ≤ 24; decide)
  have invalidRef : (requestAt m l.request.toNat).capacity ≠ 4 ∧
      (requestAt m l.request.toNat).capacity ≠ 6 ∨
      (requestAt m l.request.toNat).capacity < (active m l.list.toNat).length ∨
      (requestAt m l.request.toNat).incoming.stop < (requestAt m l.request.toNat).incoming.start := by
    rw [active_length]
    exact invalid.imp (fun unsupported => ⟨fun h => unsupported (Or.inl h),
      fun h => unsupported (Or.inr h)⟩) id
  have ref : reference m l.list.toNat l.request.toNat = (2, m) := by
    unfold reference plan
    rw [if_pos invalidRef]
  have close {t : State} {trace} (steps : Chain (transition l.code l.continuation) s trace t)
      (len : trace.length ≤ 14) (pc : t.pc = l.continuation) (status : reg t 0 = 2)
      (memory : t.mem = s.mem) (sp : t.sp = s.sp) (live : t.status = .Running)
      (regs : ∀ r : BitVec 5, 6#5 < r → reg t r = reg s r) :
      ∃ t trace, Runs (registered os) load s trace t ∧ trace.length ≤ 14 ∧
        (registered os).complete load s t ∧ (registered os).abi load s t ∧
        (registered os).status t = (result (registered os) load s).1.toBitVec ∧
        (registered os).after s t = (result (registered os) load s).2 := by
    refine ⟨t, trace, steps, len, pc, ⟨pc, sp, live, fun r hi => regs r (by bv_omega)⟩, ?_, ?_⟩
    · have eq : (reference m l.list.toNat l.request.toNat).1 = 2 := congrArg Prod.fst ref
      exact status.trans (congrArg UInt64.toBitVec eq.symm)
    · exact (congrArg memoryBytes memory).trans (congrArg Prod.snd ref).symm
  by_cases supported : cap = 4 ∨ cap = 6
  · have fields : cap < n.zeroExtend 64 ∨
        s.mem.read64 (reg s 1 + 8) < s.mem.read64 (reg s 1) := by
      rcases invalidRef with badCap | badFields
      · rw [req] at badCap
        rcases supported with h | h <;> rw [h] at badCap <;> simp at badCap
      · rw [req, active_length, count] at badFields
        exact badFields.imp (by intro h; bv_omega) id
    have header : s.mem.canRead (reg s 0) 1 = true := by
      have bytes : 1 ≤ (listLoan m l).size := by
        unfold listLoan listBytes RangesRemove.listSize
        dsimp only
        split <;> omega
      simpa [listLoan, l, layout] using admitted.listRead 0 1 (by exact bytes)
    have allowedStart : s.mem.canRead (reg s 1) 8 = true := by
      simpa [requestLoan, layout] using admitted.params 0 8 (by change 8 ≤ 24; decide)
    have allowedStop : s.mem.canRead (reg s 1 + 8) 8 = true := by
      simpa [requestLoan, layout] using admitted.params 8 8 (by change 16 ≤ 24; decide)
    obtain ⟨t, trace, steps, len, pc, status, mem, sp, live, regs⟩ :=
      invalid_fields_return l.code l.continuation s admitted.image admitted.live admitted.pc
        disjoint header allowedStart allowedStop capRead supported fields admitted.continuation
    exact close steps len pc status mem sp live regs
  · have locations : ∀ o ∈ ([0, 4, 8, 12, 16, 352, 356] : List Word),
        l.code + o ≠ l.continuation := by
      intro o member
      apply disjoint
      simp only [List.mem_cons, List.mem_nil_iff, or_false] at member
      rcases member with h | h | h | h | h | h | h <;> rw [h] <;> decide
    obtain ⟨t, trace, steps, len, pc, status, mem, sp, live, regs⟩ :=
      unsupported_capacity_return l.code l.continuation s admitted.image admitted.live admitted.pc
        admitted.continuation locations capRead (fun h => supported (Or.inl h))
        (fun h => supported (Or.inr h))
    exact close steps (by omega) pc status mem sp live regs

end Quic.RangesAdd.ARM64
