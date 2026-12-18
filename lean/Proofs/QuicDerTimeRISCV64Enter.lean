import Proofs.QuicDerTimeRISCV64EntryScope

noncomputable section
namespace Quic.DerTime.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.DerTime.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

def entryLog (b : Buffers) (x : Input) : List Event :=
  pushLog b ++ headerLog b ++ formatLog b x ++
    (if fitsFormat x then zoneLog b x ++
      (if x.content.getLast? = some 90 then initializeLog b else []) else [])

theorem entryScope (e : Loaded load a) :
    Scoped .linuxRV a.b (entryLog a.b a.input) := by
  unfold entryLog
  refine (((pushScope e).append (headerScope e)).append (formatScope e)).append ?_
  split
  next fits =>
    have pos : 0 < a.input.content.length := by have := (fitsFormat_info fits).2;omega
    refine (zoneScope e pos).append ?_
    split
    · exact initializeScope e
    · exact Scoped.empty
  · exact Scoped.empty

theorem entryBound (b : Buffers) (x : Input) :
    cost ((entryLog b x).map Observation.step) ≤ 37 := by
  rw [cost_steps]
  have bound : (formatLog b x).length ≤ 8 := by
    unfold formatLog
    split <;> simp only [List.length_append] <;> repeat' first | split | rw [List.length_append]
    all_goals simp [test23Log,test13Log,test24Log,test15Log,set2Log,set4Log]
  have tail : (if fitsFormat x then zoneLog b x ++
      (if x.content.getLast? = some 90 then initializeLog b else []) else []).length ≤ 6 := by
    split
    · split <;> simp [zoneLog,initializeLog]
    · decide
  unfold entryLog
  rw [List.length_append]
  simp only [List.length_append]
  have p : (pushLog b).length = 14 := rfl
  have h : (headerLog b).length = 6 := rfl
  omega

def canParse (x : Input) : Bool :=
  fitsFormat x && decide (x.content.getLast? = some 90)

theorem parseShape {x : Input} (h : canParse x) : Shape x (yearSize x) := by
  simp only [canParse,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨(fitsFormat_info h.1).1,(fitsFormat_info h.1).2,h.2⟩

theorem malformed {x : Input} (h : ¬ canParse x) : reference x = reject := by
  by_cases sz : fitsFormat x
  · exact reject_suffix (by simpa [canParse,sz] using h)
  · exact reject_format sz

theorem enter (e : Loaded load a) :
    ∃ t, Route engine .linuxRV a.b (children a.callee)
        ((entryLog a.b a.input).map Observation.step) a.initial t ∧
      (if canParse a.input then Iteration a t (yearSize a.input) 0 104 else Live a t 440) := by
  obtain ⟨s,r,p⟩ := push_all e
  obtain ⟨u,q,m⟩ := header e p
  obtain ⟨v,k,f⟩ := chooseYear e m
  have prefixRun := ((r).append (q)).append (k)
  have scope := entryScope e
  unfold entryLog at scope ⊢
  by_cases sz : fitsFormat a.input
  · rw [if_pos sz] at f scope ⊢
    have pos : 0 < a.input.content.length := by have := (fitsFormat_info sz).2;omega
    obtain ⟨w,d,z⟩ := checkZone e pos f
    by_cases last : a.input.content.getLast? = some 90
    · rw [if_neg (show ¬ a.input.content.getLast? ≠ some 90 from fun g => g last)] at z
      obtain ⟨t,l,it⟩ := initializeLoop e z
      rw [if_pos last] at scope ⊢
      simp only [canParse,sz,last,decide_true,Bool.and_self,if_true]
      exact ⟨t,.block (prefixRun.append (d.append l)) scope,it⟩
    · rw [if_pos last] at z
      rw [if_neg last,List.append_nil] at scope ⊢
      simp only [canParse,sz,decide_eq_false last,Bool.and_false,Bool.false_eq_true,if_false]
      exact ⟨w,.block (prefixRun.append d) scope,z.active⟩
  · rw [if_neg sz] at f scope ⊢
    rw [List.append_nil] at scope ⊢
    simp only [canParse,show fitsFormat a.input = false by simpa using sz,Bool.false_and,Bool.false_eq_true,if_false]
    exact ⟨v,.block prefixRun scope,f⟩

end Quic.DerTime.RISCV64
