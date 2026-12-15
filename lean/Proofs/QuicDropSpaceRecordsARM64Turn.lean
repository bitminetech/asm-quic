import Proofs.QuicDropSpaceRecordsARM64Probe
import Proofs.QuicDropSpaceRecordsARM64Select
import Proofs.QuicDropSpaceRecordsARM64Clear
import Proofs.QuicDropSpaceRecordsARM64Subtract

namespace Quic.DropSpaceRecords.ARM64
open Arm64 Registered
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 3200000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

variable {os : OS} {c : Call os} {s t : State} {m : Memory} {i : Nat} {d : Bytes}

theorem decideRow (h : Seen c d i s) (hi : i < c.a.r.count)
    (pc : s.pc = addr c.a.b.base (if live (info d c.a.r i) then 27 else 12)) :
    ∃ t, Route c.a.b s (choose c.a.b c.a.q c.a.r i (publicRecord (info d c.a.r i))) t ∧
      Ready c (i+1) (iteration d c.a.q c.a.r i) t := by
  let row := info d c.a.r i
  have room := c.valid.layout.infoAfter hi
  rw [connectionSize] at room
  have sep : flight c.a.q + 8 ≤ c.a.r.infoOffset i := by unfold flight;omega
  have old : readWord (writeWord d (c.a.r.infoOffset i) (retire row)) (flight c.a.q) =
      readWord d (flight c.a.q) := readWord_writeWord_outside _ _ _ _ (.inl sep)
  by_cases l : live (info d c.a.r i) = true
  · rw [if_pos l] at pc
    obtain ⟨u,p,k,whereU⟩ := compareSpace h pc
    by_cases eq : packetSpace (info d c.a.r i) = c.a.q.space
    · rw [if_pos eq] at whereU
      obtain ⟨v,q,g,x,whereV⟩ := clearRecord k whereU hi l
      have yes : selected c.a.q.space (info d c.a.r i) = true := by simp only [selected,l,eq,beq_self_eq_true,Bool.and_self]
      by_cases f : inFlight (info d c.a.r i) = true
      · rw [if_pos f] at whereV
        obtain ⟨t,post,result⟩ := deduct g whereV row x (readBound _ _)
        rw [old] at result
        simp only [choose,publicRecord,iteration,
          l,eq,yes,if_true,f]
        exact ⟨t,p.append (q.append post),result⟩
      · rw [if_neg f] at whereV
        simp only [choose,publicRecord,iteration,
          l,eq,yes,if_true,if_neg f,List.append_nil]
        exact ⟨v,p.append q,g.back whereV⟩
    · rw [if_neg eq] at whereU
      have no : selected c.a.q.space (info d c.a.r i) ≠ true := by simp [selected,eq]
      simp only [choose,publicRecord,iteration,
        l,if_true,if_neg eq,if_neg no,List.append_nil]
      exact ⟨u,p,k.toNext.back whereU⟩
  · rw [if_neg l] at pc
    have no : selected c.a.q.space (info d c.a.r i) ≠ true := by simp [selected,l]
    simp only [choose,publicRecord,iteration,if_neg l,if_neg no]
    exact ⟨s,Route.id _ _,h.toNext.back pc⟩

theorem turn (c : Call os) (i : Nat) (hi : i < c.a.r.count) (s : State)
    (h : Ready c i (progress c.a.data c.a.q c.a.r i) s) :
    ∃ t, Route c.a.b s (visit c.a.key i) t ∧
      Ready c (i+1) (iteration (progress c.a.data c.a.q c.a.r i) c.a.q c.a.r i) t := by
  have hr := (progressRing c.valid.layout c.a.data (Nat.le_of_lt hi)).trans c.valid.ring
  obtain ⟨a,g,conf,idx,pc⟩ := tested h hr (Nat.le_of_lt hi)
  rw [if_neg (by omega : ¬c.a.r.count ≤ i)] at pc
  obtain ⟨u,p,ok,loc,index,slot⟩ := invokeLookup conf hr hi pc idx
  obtain ⟨v,q,seen,whereV⟩ := observeRow ok hi loc index slot
  obtain ⟨t,tail,next⟩ := decideRow seen hi whereV
  rw [visit,c.valid.fields hi]
  exact ⟨t,g.append (p.append (q.append tail)),next⟩

end Quic.DropSpaceRecords.ARM64
