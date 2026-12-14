import Expected.QuicSlotRVBaseline
import Proofs.QuicSlotBaseline
import Proofs.QuicSlotRVIntegration

noncomputable section
namespace Quic.Slot.RISCV64

open LeanRV64D LeanRV64D.Functions
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.Baseline
open Quic.Put24.Contract (Profile Load Fits)
open Quic.Slot.Registered

set_option maxHeartbeats 800000
set_option maxRecDepth 8000

private theorem samePath {s r : Call} (h : Agrees (values s) (values r)) :
    executionPath s.mapping s.args = executionPath r.mapping r.args := by
  have ran : InRange s.mapping s.args ↔ InRange r.mapping r.args := h.valid
  unfold executionPath
  by_cases ok : InRange s.mapping s.args
  · rw [if_pos ok,if_pos (ran.mp ok)]
    have gen : Current s.mapping s.args ↔ Current r.mapping r.args := h.current ok
    by_cases hit : Current s.mapping s.args
    · have flag : Vacant s.mapping s.args ↔ Vacant r.mapping r.args := h.empty ok hit
      rw [if_pos hit,if_pos (gen.mp hit)]
      simp only [flag]
    · rw [if_neg hit,if_neg (mt gen.mpr hit)]
  · rw [if_neg ok,if_neg (mt ran.mpr ok)]

private theorem sameTrace {s r : Call} (base : s.args.base = r.args.base) (p : ptrs s = ptrs r)
    (h : Agrees (values s) (values r)) : expectedTrace s = expectedTrace r := by
  unfold expectedTrace
  rw [samePath h]
  apply List.map_congr_left
  intro i _
  have off : candidateAddr s.mapping s.args = candidateAddr r.mapping r.args :=
    by
      change (ptrs s).state + (values s).offset = (ptrs r).state + (values r).offset
      rw [p,h.offset]
  simp only [ptrs,Pointers.mk.injEq] at p
  obtain ⟨_,a,b,c,d,e,f⟩ := p
  simp only [event,sitePC,off,a,b,c,d,e,base]

private theorem bounded (s : Call) : Bounded .linuxRV (executionPath s.mapping s.args) := by
  unfold Bounded executionPath
  split <;> repeat' first | split | decide +kernel

private theorem bounds (s : Call) :
    FetchBounds .linuxRV s.args.base (expectedTrace s) := by
  refine ⟨(executionPath s.mapping s.args),bounded s,?_⟩
  simp only [expectedTrace,List.map_map]
  rfl

private theorem candidateFits {s : Call} {kind size}
    (layout : Layout kind s.args.state (table s.mapping s.args) (count s.mapping s.args) (stride s.mapping s.args) size) (valid : InRange s.mapping s.args) :
    Fits ⟨s.args.state, size⟩ ⟨.read, candidateAddr s.mapping s.args, 4⟩ ∧
    Fits ⟨s.args.state, size⟩ ⟨.read, candidateAddr s.mapping s.args + 4, 4⟩ := by
  obtain ⟨_, _, address, _, extent, slotSize⟩ := candidate_address kind _ _ _ _ _ size layout valid
  change (candidateAddr s.mapping s.args).toNat = (s.args.state).toNat + ((values s).offset).toNat at address
  change (candidateAddr s.mapping s.args).toNat + (stride s.mapping s.args).toNat ≤
    (s.args.state).toNat + size at extent
  have room : (candidateAddr s.mapping s.args).toNat + 4 < 2^64 := by
    have limit := layout.stateExtent
    omega
  have updated : (candidateAddr s.mapping s.args + 4).toNat = (candidateAddr s.mapping s.args).toNat + 4 := by
    rw [BitVec.toNat_add]
    exact Nat.mod_eq_of_lt room
  simp only [Fits, updated]
  omega

private theorem candidateSite {s : Call} {i : Nat} (site : i ∈ executionPath s.mapping s.args)
    (which : i = 36 ∨ i = 46) : InRange s.mapping s.args := by
  by_cases valid : InRange s.mapping s.args
  · exact valid
  · rcases which with rfl | rfl <;> simp [executionPath, valid] at site

private theorem dataRegions (s : Call) (kind : TableKind) (size : Nat)
    (layout : Layout kind s.args.state (table s.mapping s.args) (count s.mapping s.args)
      (stride s.mapping s.args) size) : DataRegions s size (expectedTrace s) := by
  constructor
  · intro pc input output occurrence address width seen
    obtain ⟨i, atSite, observation⟩ := List.mem_map.mp occurrence
    have read := congrArg (fun x : Observation => x.2.1) observation
    rw [seen] at read
    change (event s.mapping s.args i).2.1 = some (address, width) at read
    have sites : i ∈ [0,2,18,26,36,46] := by
      unfold event at read
      split at read <;> simp_all
    simp only [List.mem_cons, List.not_mem_nil, or_false] at sites
    rcases sites with rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [event] at read <;> rcases read with ⟨rfl, rfl⟩
    · exact Or.inl ⟨by simp, rfl⟩
    · exact Or.inl ⟨by simp, rfl⟩
    · exact Or.inl ⟨by simp, rfl⟩
    · exact Or.inl ⟨by simp, rfl⟩
    · have valid := candidateSite atSite (Or.inl rfl)
      exact Or.inr ⟨valid, rfl, (candidateFits layout valid).1⟩
    · have valid := candidateSite atSite (Or.inr rfl)
      exact Or.inr ⟨valid, rfl, (candidateFits layout valid).2⟩
  · intro pc input output occurrence address width seen
    obtain ⟨i, _, observation⟩ := List.mem_map.mp occurrence
    have write := congrArg (fun x : Observation => x.2.2) observation
    rw [seen] at write
    by_cases stored : i = 56
    · simpa [event, stored] using write.symm
    · simp [event, stored] at write

theorem equal : Equal (Registered.requirements registered) := by
  apply baseline
  · intro l k n s e
    obtain ⟨t,run,_⟩ := audited _ _ _ _ _ e.1.entry
    exact ⟨expectedTrace s,t,run,rfl⟩
  · intro l k n s a t e run
    obtain ⟨u,steps,path,audit,store,status,pc,frame⟩ := audited _ _ _ _ _ e.1.entry
    have eq : t = u := (EStateM.Result.ok.inj (run.1.symm.trans steps)).2
    subst u
    refine ⟨status,⟨path,audit,store,status,pc,frame⟩,byte_effects _ _ _ _ _ t e.1.entry run.1,?_,?_⟩
    · rw [run.2,← e.1.base]
      exact bounds s
    · rw [run.2]
      exact dataRegions s k n e.2.state
  · intro l k n s a t r b u es er p h x y
    exact x.2.trans ((sameTrace (es.1.base.trans er.1.base.symm) p h).trans y.2.symm)
  · exact caller_continuation

theorem linux_equal : LinuxExpected := equal

end Quic.Slot.RISCV64
