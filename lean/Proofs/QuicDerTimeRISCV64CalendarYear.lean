import Proofs.QuicDerTimeRISCV64YearAdd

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

variable {n : Nat} {y : Address}

def convertLog (b : Buffers) (x : Input) (n : Nat) : List Event :=
  shortYearLog b ++ (if x.tag ≠ 23 then [] else
    centuryLog b ++ ((if 50 ≤ (value x n 0).toNat then [] else plus100Log b) ++ plus1900Log b))

theorem convert (e : Loaded load a) (sh : Shape a.input n)
    (c : YearReg a s n (value a.input n 0) 172) :
    ∃ t, Runs a (convertLog a.b a.input n) s t ∧ YearReg a t n (yearWord a.input n) 194 := by
  obtain ⟨u,r,h⟩ := shortYear e c
  simp only [shortWord a.input] at h
  unfold convertLog
  by_cases tag : a.input.tag ≠ 23
  · rw [if_pos tag] at h
    rw [if_pos tag,List.append_nil]
    rw [yearLong sh tag] at h
    exact ⟨u,r,h⟩
  · rw [if_neg tag] at h ⊢
    have eq := yearShort sh (by simpa using tag)
    obtain ⟨v,q,m⟩ := century e h
    by_cases ge : 50 ≤ (value a.input n 0).toNat
    · rw [if_pos ge] at m eq ⊢
      obtain ⟨t,k,y⟩ := plus1900 e m
      rw [eq] at y
      exact ⟨t,r.append (q.append k),y⟩
    · rw [if_neg ge] at m eq ⊢
      obtain ⟨w,l,f⟩ := plus100 e m
      obtain ⟨t,k,y⟩ := plus1900 e f
      rw [eq] at y
      exact ⟨t,r.append (q.append (l.append k)),y⟩

def yearLog (b : Buffers) (x : Input) (n : Nat) : List Event :=
  yearReadLog b ++ (badYearLog b ++
    (if value x n 0 = -1 then [] else convertLog b x n ++ zeroYearLog b))

theorem yearScope (e : Loaded load a) (n : Nat) :
    Scoped .linuxRV a.b (yearLog a.b a.input n) := by
  refine (yearReadScope e).append ((badYearScope e).append ?_)
  split
  · exact Scoped.empty
  refine Scoped.append ?_ (zeroYearScope e)
  refine (shortYearScope e).append ?_
  split
  · exact Scoped.empty
  refine (centuryScope e).append (Scoped.append ?_ (plus1900Scope e))
  split
  · exact Scoped.empty
  · exact plus100Scope e

theorem yearBound (b : Buffers) (x : Input) (n : Nat) :
    (yearLog b x n).length ≤ 11 := by
  unfold yearLog convertLog
  split
  · simp [yearReadLog,badYearLog]
  · split
    · simp [yearReadLog,badYearLog,shortYearLog,zeroYearLog]
    · split <;> simp [yearReadLog,badYearLog,shortYearLog,centuryLog,plus100Log,plus1900Log,zeroYearLog]

theorem readCalendarYear (e : Loaded load a) (sh : Shape a.input n)
    (it : Iteration a s n 6 164) :
    ∃ t, Runs a (yearLog a.b a.input n) s t ∧
      (if bad a.input n then Live a t 440
       else YearReg a t n (yearWord a.input n) 198) := by
  obtain ⟨u,r,c⟩ := yearRead e it
  obtain ⟨v,q,h⟩ := badYear e c
  unfold yearLog bad
  by_cases invalid : value a.input n 0 = -1
  · rw [if_pos invalid] at h ⊢
    simp only [decide_eq_true invalid,Bool.true_or,if_true,List.append_nil]
    exact ⟨v,r.append q,h.fields.live⟩
  · rw [if_neg invalid] at h ⊢
    obtain ⟨w,k,y⟩ := convert e sh h
    obtain ⟨t,l,z⟩ := zeroYear e y
    simp only [decide_eq_false invalid,Bool.false_or,decide_eq_true_eq]
    refine ⟨t,r.append (q.append (k.append l)),?_⟩
    change if yearWord a.input n = 0#64 then Live a t 440 else YearReg a t n (yearWord a.input n) 198
    by_cases zero : yearWord a.input n = 0#64
    · rw [if_pos zero] at z ⊢
      exact z.fields.live
    · rw [if_neg zero] at z ⊢
      exact z

end Quic.DerTime.RISCV64
