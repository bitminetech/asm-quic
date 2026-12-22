import Proofs.QuicMaybeKeyUpdateRISCV64TimerWords

noncomputable section
namespace Quic.MaybeKeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.MaybeKeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 3500000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (within atByte inside)
open Quic.KeyUpdate (writable Outside Framed Covers)
open Quic.NextRxKeys.RISCV64 (wordRead)
variable {i j k n off : Nat} {v x y : RAMMachine} {z w : Address}

open Quic.PhaseStart (phaseFirstOffset previousUntilOffset)
open Quic.PhaseStart.RISCV64 (Runs Resources)
open Quic.PTOPeriodUncapped.RISCV64 (relativeAddress)

theorem timerArea (e : Entry p base s perm) (v : RAMMachine) {idx : Nat}
    (w : Quic.PhaseStart.RISCV64.writes (placement p) (timer base s v) idx) :
    extra p s idx := by
  rcases w with ⟨i,hi,j,hj,own⟩ | ⟨d,hd,j,hj,own⟩
  · refine Or.inl ⟨1936+8 * i+j,by omega,?_⟩
    have loc : timerStack s = offset (bottom s) 1936 := by
      unfold timerStack stack offset bottom
      bv_omega
    change (p.physical (offset (offset (timerStack s) (8 * i)) j)).toNat = idx at own
    simp only [loc,offset,BitVec.add_assoc,← BitVec.ofNat_add] at own
    simpa only [Nat.add_assoc] using own
  · refine Or.inr ⟨offset (conn s+d) j,Or.inr ?_,own⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · exact Or.inr (inside (e.layout.part (i:=2024) (k:=8) (by decide) (by decide)).bound hj)
    · exact Or.inl (inside (e.layout.part (i:=2008) (k:=8) (by decide) (by decide)).bound hj)

theorem timerFar (e : Entry p base s perm) (g : Resources (placement p) (timer base s v))
    (far : ¬within (bottom s) 2096 a) (nt : ¬timerWrites (conn s) a) :
    ¬Quic.PhaseStart.RISCV64.writes (placement p) (timer base s v) (p.physical a).toNat := by
  rintro (⟨i,hi,j,hj,own⟩ | ⟨d,hd,j,hj,own⟩)
  · have eq := g.unique _ (Quic.PhaseStart.RISCV64.stackLoc _ i hi) j hj a
      (BitVec.eq_of_toNat_eq own)
    change offset (offset (timerStack s) (8 * i)) j = a at eq
    rw [show offset (offset (timerStack s) (8 * i)) j = offset (timerStack s) (8 * i+j) from addOffset _ _ _] at eq
    apply far
    rw [← eq]
    exact timerCover e _ (inside (timerFit e) (by omega))
  · apply nt
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hd
    rcases hd with rfl|rfl
    · have eq := g.unique _ (Quic.PhaseStart.RISCV64.firstLoc _) j hj a (BitVec.eq_of_toNat_eq own)
      rw [← eq]
      exact Or.inr (inside (e.layout.part (i:=2024) (k:=8) (by decide) (by decide)).bound hj)
    · have eq := g.unique _ (Quic.PhaseStart.RISCV64.deadlineLocation _) j hj a (BitVec.eq_of_toNat_eq own)
      rw [← eq]
      exact Or.inl (inside (e.layout.part (i:=2008) (k:=8) (by decide) (by decide)).bound hj)

theorem timerFrame (e : Entry p base s perm)
    (h : Quic.PhaseStart.RISCV64.Frame (placement p) (timer base s v) x) : AccessFrame v x (extra p s) := by
  refine ⟨⟨?_,h.retains⟩,fun i hi => h.ram i (fun w => hi (timerArea e v w))⟩
  intro r hr
  apply h.regs
  unfold Quic.PhaseStart.RISCV64.maintained
  repeat' constructor
  all_goals intro eq;subst r;contradiction

end Quic.MaybeKeyUpdate.RISCV64
