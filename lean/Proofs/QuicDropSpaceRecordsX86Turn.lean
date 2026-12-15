import Proofs.QuicDropSpaceRecordsX86Lookup
import Proofs.QuicDropSpaceRecordsX86Clear
import Proofs.QuicDropSpaceRecordsX86Sub
import Expected.QuicDropSpaceRecordsX86Baseline
import Proofs.QuicDropSpaceRecordsScan

namespace Quic.DropSpaceRecords.X86_64
open X86
open Quic.Baseline (Region)
open Quic.Put24.Contract (Load Profile)

set_option maxHeartbeats 1100000
set_option maxRecDepth 12000
set_option linter.unusedSimpArgs false

open Registered (Input Buffers Loan Valid Loaded Mirrors Fits view offset conn Public)
open Quic.RecordAt.X86_64 (OS ambient nonvolatile)
open Registered (w wn fits separate position)
variable {os : OS} {c : Call os} {s t : Cpu} {m : Mem} {d : Bytes} {k : Public} {i : Nat}

theorem decideRow (h : Seen c i d s) (hi : i < c.a.r.count)
    (balance : c.key.bytesInFlight - paid c.key i = readWord d (flight c.a.q))
    (pc : s.rip = c.a.b.base + (if live (info d c.a.r i) then 89 else 30)) :
    ∃ t, Route c.a.b.base s (choose c.key i (publicRecord (info d c.a.r i))) t ∧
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
      have yes : DropSpaceRecords.selected c.a.q.space (info d c.a.r i) = true := by simp only [DropSpaceRecords.selected,l,eq,beq_self_eq_true,Bool.and_self]
      by_cases f : inFlight (info d c.a.r i) = true
      · rw [if_pos f] at whereV
        obtain ⟨t,post,result⟩ := deduct g whereV row x (readBound _ _) (balance.trans old.symm)
        rw [old] at result
        simp only [choose,show c.key.q.space = c.a.q.space from rfl,publicRecord,iteration,
          l,eq,yes,if_true,f]
        exact ⟨t,p.append (q.append post),result⟩
      · rw [if_neg f] at whereV
        simp only [choose,show c.key.q.space = c.a.q.space from rfl,publicRecord,iteration,
          l,eq,yes,if_true,if_neg f,List.append_nil]
        exact ⟨v,p.append q,⟨g,whereV⟩⟩
    · rw [if_neg eq] at whereU
      have no : DropSpaceRecords.selected c.a.q.space (info d c.a.r i) ≠ true := by simp [DropSpaceRecords.selected,eq]
      simp only [choose,show c.key.q.space = c.a.q.space from rfl,publicRecord,iteration,
        l,if_true,if_neg eq,if_neg no,List.append_nil]
      exact ⟨u,p,⟨k.toLoop,whereU⟩⟩
  · rw [if_neg l] at pc
    have no : DropSpaceRecords.selected c.a.q.space (info d c.a.r i) ≠ true := by simp [DropSpaceRecords.selected,l]
    simp only [choose,show c.key.q.space = c.a.q.space from rfl,publicRecord,iteration,if_neg l,if_neg no]
    exact ⟨s,Route.done _,⟨h.toLoop,pc⟩⟩

theorem turn (c : Call os) (i : Nat) (hi : i < c.a.r.count) (s : Cpu)
    (h : Ready c i (progress c.a.data c.a.q c.a.r i) s) :
    ∃ t, Route c.a.b.base s (visit c.a.key i) t ∧
      Ready c (i+1) (iteration (progress c.a.data c.a.q c.a.r i) c.a.q c.a.r i) t := by
  have hr := (progressRing c.valid.layout c.a.data (Nat.le_of_lt hi)).trans c.valid.ring
  obtain ⟨a,g,conf,pc⟩ := tested h hr (Nat.le_of_lt hi)
  rw [if_neg (by omega : ¬c.a.r.count ≤ i)] at pc
  obtain ⟨u,p,ok,loc,slot⟩ := invokeLookup conf hr hi pc
  obtain ⟨v,q,seen,whereV⟩ := observeRow ok hi loc slot
  have balance : c.key.bytesInFlight - paid c.key i =
      readWord (progress c.a.data c.a.q c.a.r i) (flight c.a.q) := by
    have initial : c.key.bytesInFlight = readWord c.a.data (flight c.a.q) := by
      dsimp only [Call.key,Registered.Input.key]
    rw [progressFlight,initial,Call.key,paidSum c i (Nat.le_of_lt hi)]
  obtain ⟨t,tail,next⟩ := decideRow seen hi balance whereV
  rw [visit,c.valid.fields hi]
  have run := g.append (p.append (q.append tail))
  rw [List.append_assoc] at run
  dsimp only [Call.key] at run
  exact ⟨t,run,next⟩


end Quic.DropSpaceRecords.X86_64
