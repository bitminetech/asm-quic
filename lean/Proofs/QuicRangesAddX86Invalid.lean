import Proofs.QuicRangesAddX86Bytes
import Proofs.QuicRangesAddX86Fetch
import Proofs.QuicRangesAddReference

namespace Quic.RangesAdd.X86_64

open X86 Quic.Baseline Quic.RangesAdd.Registered
open Quic.Put24.Contract (Load)

set_option maxRecDepth 4000 in
theorem offset_apart (os : OS) (load : Load os.profile) (s : Cpu)
    (loans : Loans os.profile image (memoryBytes s.mem) (layout load s))
    (off : Nat) (inside : off < 298) :
    address load.actualEntry off ≠ (layout load s).continuation := by
  intro eq
  apply loans.continuationCode
  rw [← eq]
  have extent : load.actualEntry.toNat + 298 ≤ 2 ^ 64 := loans.code
  have offSmall : off < 2 ^ 64 := by omega
  have sumSmall : load.actualEntry.toNat + off < 2 ^ 64 := by omega
  change Region.Contains ⟨load.actualEntry, 298⟩ (address load.actualEntry off)
  simp only [Region.Contains, address, BitVec.toNat_add, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt offSmall, Nat.mod_eq_of_lt sumSmall]
  omega

/-- A registered x86-64 request rejected by the reference returns status 2 with byte rollback. -/
theorem registered_invalid (os : OS) (load : Load os.profile) (s : Cpu)
    (entered : Entered (registered os) load s)
    (invalid : let l := layout load s
      let m := memoryBytes s.mem
      let req := requestAt m l.request.toNat
      ¬ RangesRemove.supportedCapacity req.capacity ∨
        req.capacity < RangesRemove.count m l.list.toNat ∨ req.incoming.stop < req.incoming.start) :
    ∃ t trace, Runs (registered os) load s trace t ∧ trace.length ≤ 14 ∧
      (let l := layout load s
       let m := memoryBytes s.mem
       trace = invalidTrace l.code l.list l.request l.stack
         (BitVec.ofNat 64 (requestAt m l.request.toNat).capacity) (RangesRemove.count m l.list.toNat)) ∧
      (registered os).complete load s t ∧ (registered os).abi load s t ∧
      (registered os).status t = (result (registered os) load s).1.toBitVec ∧
      (registered os).after s t = (result (registered os) load s).2 := by
  obtain ⟨admitted, loans⟩ := entered
  let l := layout load s
  let m := memoryBytes s.mem
  let cap := s.mem.readSize .q (s.regs.rsi + 16)
  have requestFits : s.regs.rsi.toNat + 24 ≤ 2 ^ 64 := loans.request
  have req : requestAt m l.request.toNat =
      ⟨⟨s.mem.readSize .q s.regs.rsi, s.mem.readSize .q (s.regs.rsi + 8)⟩, cap.toNat⟩ := by
    simpa [l, layout, m, cap] using requestAt_machine s.mem s.regs.rsi.toNat requestFits
  have count : RangesRemove.count m l.list.toNat = (entryCount s).toNat := by
    rw [entryCount, BitVec.toNat_setWidth_of_le (by decide : 8 ≤ 64)]
    simpa [l, layout, m] using count_machine s.mem s.regs.rdi.toNat s.regs.rdi.isLt
  have invalidRef : ((requestAt m l.request.toNat).capacity ≠ 4 ∧
      (requestAt m l.request.toNat).capacity ≠ 6) ∨
      (requestAt m l.request.toNat).capacity < (active m l.list.toNat).length ∨
      (requestAt m l.request.toNat).incoming.stop < (requestAt m l.request.toNat).incoming.start := by
    rw [active_length]
    exact invalid.imp (fun unsupported => ⟨fun h => unsupported (Or.inl h),
      fun h => unsupported (Or.inr h)⟩) id
  have ref : reference m l.list.toNat l.request.toNat = (2, m) := by
    unfold reference plan
    rw [if_pos invalidRef]
  have bad : (cap ≠ 4 ∧ cap ≠ 6) ∨ cap.toNat < (entryCount s).toNat ∨
      (s.mem.readSize .q (s.regs.rsi + 8)).toNat < (s.mem.readSize .q s.regs.rsi).toNat := by
    rw [req, active_length, count] at invalidRef
    rcases invalidRef with ⟨notFour, notSix⟩ | fields
    · exact Or.inl ⟨fun h => notFour (congrArg BitVec.toNat h),
        fun h => notSix (congrArg BitVec.toNat h)⟩
    · exact Or.inr fields
  obtain ⟨t, trace, run, len, shape, pc, live, sp, memory, status, regs⟩ :=
    run_invalid l.code l.continuation s admitted.image admitted.pc admitted.live
      (offset_apart os load s loans) admitted.codeCanonical admitted.continuation
      admitted.continuationCanonical bad
  refine ⟨t, trace, run, len, ?_, pc, ⟨pc, sp, live, regs⟩, ?_, ?_⟩
  · dsimp only
    rw [shape, req, count]
    simp
    rfl
  · have eq : (reference m l.list.toNat l.request.toNat).1 = 2 := congrArg Prod.fst ref
    exact status.trans (congrArg UInt64.toBitVec eq.symm)
  · exact (congrArg memoryBytes memory).trans (congrArg Prod.snd ref).symm

end Quic.RangesAdd.X86_64
