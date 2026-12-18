import Proofs.QuicDerTimeVerdict
import Proofs.QuicDerTimeRISCV64MonthLength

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

variable {n : Nat}

def dateLog (b : Buffers) (x : Input) (n : Nat) :=
  dateReadLog b ++ (monthIndexLog b ++ (monthRangeLog b ++
    (if 11 < (value x n 1 - 1#64).toNat then [] else
      noDayLog b ++ (if value x n 2 = 0#64 then [] else
        limitLog b x n ++ dayRangeLog b))))

theorem dateScope (e : Loaded load a) (n : Nat) :
    Scoped .linuxRV a.b (dateLog a.b a.input n) := by
  refine (dateReadScope e).append ((monthIndexScope e).append ((monthRangeScope e).append ?_))
  split
  · exact Scoped.empty
  refine (noDayScope e).append ?_
  split
  · exact Scoped.empty
  exact (limitScope e n).append (dayRangeScope e)

theorem dateBound (b : Buffers) (x : Input) (n : Nat) :
    (dateLog b x n).length ≤ 21 := by
  have := limitBound b x n
  unfold dateLog
  split
  · simp [dateReadLog,monthIndexLog,monthRangeLog]
  split
  · simp [dateReadLog,monthIndexLog,monthRangeLog,noDayLog]
  simp [dateReadLog,monthIndexLog,monthRangeLog,noDayLog,dayRangeLog]
  omega

theorem checkDate (e : Loaded load a) (c : YearReg a s n (yearWord a.input n) 198) :
    ∃ t, Runs a (dateLog a.b a.input n) s t ∧
      (if wrongDate a.input n then Live a t 440 else DateReg a t n 270) := by
  obtain ⟨u,r,h⟩ := dateRead e c
  obtain ⟨v,q,k⟩ := monthIndex e h
  obtain ⟨w,d,f⟩ := monthRange e k
  unfold dateLog
  simp only [wrongDate,Bool.or_eq_true,decide_eq_true_eq]
  by_cases badMonth : 11 < (value a.input n 1 - 1#64).toNat
  · rw [if_pos badMonth] at f ⊢
    simp only [badMonth,true_or,if_true,List.append_nil]
    exact ⟨w,r.append (q.append d),f.fields.live⟩
  rw [if_neg badMonth] at f ⊢
  simp only [badMonth,false_or]
  obtain ⟨x,l,g⟩ := noDay e f.date
  by_cases zero : value a.input n 2 = 0#64
  · rw [if_pos zero] at g ⊢
    simp only [zero,true_or,if_true,List.append_nil]
    exact ⟨x,r.append (q.append (d.append l)),g.fields.live⟩
  rw [if_neg zero] at g ⊢
  simp only [zero,false_or]
  obtain ⟨y,j,p⟩ := monthLength e g badMonth
  obtain ⟨t,o,z⟩ := dayRange e p
  refine ⟨t,r.append (q.append (d.append (l.append (j.append o)))),?_⟩
  split
  next bad => rw [if_pos bad] at z;exact z.fields.live
  next good => rw [if_neg good] at z;exact z.date

def clockLog (b : Buffers) (x : Input) (n : Nat) :=
  clockReadLog b ++ (hourRangeLog b ++
    (if 23 < (value x n 3).toNat then [] else minuteRangeLog b ++
      (if 59 < (value x n 4).toNat then [] else secondRangeLog b)))

theorem clockScope (e : Loaded load a) (n : Nat) :
    Scoped .linuxRV a.b (clockLog a.b a.input n) := by
  refine (clockReadScope e).append ((hourRangeScope e).append ?_)
  split
  · exact Scoped.empty
  refine (minuteRangeScope e).append ?_
  split
  · exact Scoped.empty
  exact secondRangeScope e

theorem clockBound (b : Buffers) (x : Input) (n : Nat) :
    (clockLog b x n).length ≤ 9 := by
  unfold clockLog
  split
  · simp [clockReadLog,hourRangeLog]
  split <;> simp [clockReadLog,hourRangeLog,minuteRangeLog,secondRangeLog]

theorem checkClock (e : Loaded load a) (c : DateReg a s n 270) :
    ∃ t, Runs a (clockLog a.b a.input n) s t ∧
      (if wrongTime a.input n then Live a t 440 else ClockRegs a t n 294) := by
  obtain ⟨u,r,h⟩ := clockRead e c
  obtain ⟨v,q,k⟩ := hourRange e h
  unfold clockLog
  simp only [wrongTime,Bool.or_eq_true,decide_eq_true_eq]
  by_cases hour : 23 < (value a.input n 3).toNat
  · rw [if_pos hour] at k ⊢
    simp only [hour,true_or,if_true,List.append_nil]
    exact ⟨v,r.append q,k.fields.live⟩
  rw [if_neg hour] at k ⊢
  simp only [hour,false_or]
  obtain ⟨w,d,f⟩ := minuteRange e k
  by_cases minute : 59 < (value a.input n 4).toNat
  · rw [if_pos minute] at f ⊢
    simp only [minute,true_or,if_true,List.append_nil]
    exact ⟨w,r.append (q.append d),f.fields.live⟩
  rw [if_neg minute] at f ⊢
  simp only [minute,false_or]
  obtain ⟨t,l,z⟩ := secondRange e f
  refine ⟨t,r.append (q.append (d.append l)),?_⟩
  split
  next bad => rw [if_pos bad] at z;exact z.fields.live
  next good => rw [if_neg good] at z;exact z.clock

end Quic.DerTime.RISCV64
