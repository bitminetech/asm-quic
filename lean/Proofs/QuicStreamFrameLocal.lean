import Proofs.QuicStreamFrameGateProtect

namespace Quic.StreamFrame.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt written)

variable {p : Profile} {b : Buffers} {m t u : Bytes} {w : Address}
    {slots : List (Nat × Address)} {i : Nat}

theorem Installed.restrict (bank : Installed p b m t slots) {xs : List (Nat × Address)}
    (part : ∀ x ∈ xs, x ∈ slots) : Installed p b m t xs :=
  ⟨bank.outside,fun d v h => bank.value d v (part _ h),
    fun d v h => bank.aligned d v (part _ h)⟩

theorem Installed.tail (bank : Installed p b m t ((i,w)::slots)) : Installed p b m t slots :=
  bank.restrict (fun _ h => List.mem_cons_of_mem _ h)

def decision (b : Buffers) :=
  (MayElicit.decisionWord {b.q.gate with needsReference := 1}).toBitVec

theorem decision_eq (b : Buffers) :
    decision b = if admitted b.q then 1 else 0 := by
  unfold decision MayElicit.decisionWord admitted
  split <;> rfl

theorem Installed.lastWord (bank : Installed p b m t slots) (g : Geometry p b)
    (fresh : ∀ d ∈ slots.map Prod.fst, bodyStart p + 128 ≤ d ∨ d+8 ≤ bodyStart p + 120)
    (store : u = written t (localPtr p b 120) w) :
    Installed p b m u slots ∧ wordAt u (localPtr p b 120) = w := by
  have push := bank.push (i := bodyStart p+120) (w := w) g
    (by cases p <;> decide) (by cases p <;> decide) fresh store
  exact ⟨push.tail,push.value _ _ (.head _)⟩

end Quic.StreamFrame.Registered
