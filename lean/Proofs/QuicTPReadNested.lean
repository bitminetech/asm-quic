import Proofs.QuicTPReadArguments

namespace Quic.TPRead.Registered

open Quic.Baseline
open Quic.Vget (TraceEvent relativeAddress)
open EthLib.Networking.Quic (Varint)

def Before (target : Address) (log : List TraceEvent) : Prop :=
  ∀ event ∈ log, event.1 ≠ target

variable {target base : Address} {xs ys : List TraceEvent} {e : TraceEvent}

theorem before_cons : Before target (e :: xs) ↔ e.1 ≠ target ∧ Before target xs := by
  simp [Before]

theorem before_nil : Before target [] := by simp [Before]

theorem before_append : Before target (xs ++ ys) ↔ Before target xs ∧ Before target ys := by
  simp [Before,List.mem_append,or_imp,forall_and]

theorem before_flatMap {f : Nat → List TraceEvent} {ns : List Nat} :
    Before target (ns.flatMap f) ↔ ∀ i ∈ ns, Before target (f i) := by
  constructor
  · intro h i hi event he
    exact h event (List.mem_flatMap.mpr ⟨i,hi,he⟩)
  · intro h event hit
    obtain ⟨i,hi,he⟩ := List.mem_flatMap.mp hit
    exact h i hi _ he

theorem before_site (far : 100 ≤ (target-base).toNat) (i : Nat) (small : i < 100) :
    relativeAddress base i ≠ target := by
  rintro rfl
  rw [relativeAddress,BitVec.add_comm,BitVec.add_sub_cancel,BitVec.toNat_ofNat] at far
  have := Nat.mod_le i (2^64)
  omega

def decodedStatus (wire : Wire) : Address :=
  match (Varint.decodeList wire).toOption with
  | none => 2
  | some _ => 0

def decodedMemory (wire : Wire) (initial : α) (store : Address → Address → α) :=
  match (Varint.decodeList wire).toOption with
  | none => initial
  | some (n,_) => store (BitVec.ofNat 64 (width wire)) (BitVec.ofNat 64 n.val)

variable {wire : Wire} {mem : Quic.Equal.ByteMemory} {src cap : Address}

theorem decoderStatus (h : Stores mem src (window wire)) (len : cap = count wire) :
    Vget.statusWord cap mem src = decodedStatus wire := by
  rw [Vget.statusWord,scratch_result h (len ▸ count_eq wire),decodedStatus]
  cases (Varint.decodeList wire).toOption <;> rfl

theorem decoderMemory (h : Stores mem src (window wire)) (len : cap = count wire)
    (initial : α) (store : Address → Address → α) :
    Vget.writeReference cap mem src initial store = decodedMemory wire initial store := by
  rw [Vget.writeReference,scratch_result h (len ▸ count_eq wire),decodedMemory]
  cases (Varint.decodeList wire).toOption <;> rfl

end Quic.TPRead.Registered
