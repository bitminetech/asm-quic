import Expected.QuicOnAckContract
import Expected.QuicRTTSampleContract

namespace Quic.OnAck.Registered
open Quic.Baseline
open Quic.RTTSample (TraceEvent relativeAddress)

/-- Stop with the first retirement of the callee's return instruction. -/
def StopsAt (pc : Address) : List TraceEvent → Prop
  | [] => False
  | e::es => if e.1 = pc then es = [] else StopsAt pc es

def BeforeRet (pc : Address) (es : List TraceEvent) := ∀ e ∈ es, e.1 ≠ pc

variable {pc : Address} {xs ys : List TraceEvent} {e : TraceEvent}

theorem StopsAt.last (h : BeforeRet pc xs) (atEnd : e.1 = pc) : StopsAt pc (xs ++ [e]) := by
  induction xs with
  | nil => simp [StopsAt,atEnd]
  | cons x xs ih =>
    rw [List.cons_append,StopsAt,if_neg (h x (by simp))]
    exact ih (fun a ma => h a (List.mem_cons_of_mem _ ma))

theorem StopsAt.pair {a : TraceEvent} (h : BeforeRet pc xs) (miss : a.1 ≠ pc)
    (atEnd : e.1 = pc) : StopsAt pc (xs ++ [a,e]) := by
  induction xs with
  | nil => simp [StopsAt,miss,atEnd]
  | cons x xs ih =>
    rw [List.cons_append,StopsAt,if_neg (h x (by simp))]
    exact ih (fun y my => h y (List.mem_cons_of_mem _ my))

theorem BeforeRet.append (h : BeforeRet pc xs) (k : BeforeRet pc ys) :
    BeforeRet pc (xs ++ ys) :=
  fun e mem => (List.mem_append.mp mem).elim (h e) (k e)

theorem BeforeRet.choose {q : Prop} [Decidable q] (h : BeforeRet pc xs) (k : BeforeRet pc ys) :
    BeforeRet pc (if q then xs else ys) := by split <;> assumption

theorem BeforeRet.single {b : Address} {i j : Nat} {rd wr : Option (Address × Nat)}
    (diff : BitVec.ofNat 64 i ≠ BitVec.ofNat 64 j)
    (h : BeforeRet (relativeAddress b j) xs) :
    BeforeRet (relativeAddress b j) ((relativeAddress b i,rd,wr)::xs) := by
  intro a ma
  rcases List.mem_cons.mp ma with rfl|mem
  · intro eq
    apply diff
    change b + BitVec.ofNat 64 i = b + BitVec.ofNat 64 j at eq
    bv_omega
  · exact h a mem

theorem BeforeRet.nil : BeforeRet pc [] := by simp [BeforeRet]

end Quic.OnAck.Registered
