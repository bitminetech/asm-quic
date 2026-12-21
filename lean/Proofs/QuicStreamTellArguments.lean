import Proofs.QuicStreamTellPosted

namespace Quic.StreamTell.Registered
open Quic.Baseline
open Quic.Put24.Contract (Profile)
open Quic.HeapAlloc (Bytes)
open Quic.StreamFree.Registered (wordAt written)

def argumentSlots (p : Profile) (kind : Address) (n : Nat) (slots : List (Nat × Address)) :=
  (actionArg p + 8,BitVec.ofNat 64 n)::(actionArg p,kind)::slots

def ActionSpace (p : Profile) (slots : List (Nat × Address)) : Prop :=
  ∀ d ∈ slots.map Prod.fst, d+8 ≤ actionArg p ∨ actionOut p + 8 ≤ d

structure ListReady (b : Buffers) (m : Bytes) (count n : Nat) : Prop where
  enough : 24 + count + n ≤ b.capacity
  aligned : count % 8 = 0
  width : 16 ≤ n
  multiple : n % 8 = 0
  size : (wordAt m b.actions).toNat = b.capacity
  offset : wordAt m (b.actions + 8) = 24
  used : (wordAt m (b.actions + 16)).toNat = count

variable {p : Profile} {b : Buffers} {m s t u : Bytes} {kind : Address} {count n : Nat}
    {slots : List (Nat × Address)}

theorem ActionSpace.out (space : ActionSpace p slots) :
    ∀ d ∈ slots.map Prod.fst, actionOut p + 8 ≤ d ∨ d+8 ≤ actionOut p := by
  intro d hd
  have h := space d hd
  unfold actionArg actionOut at *
  omega

theorem Installed.forget {old : List (Nat × Address)} (bank : Installed p b m s old)
    (sub : ∀ x ∈ slots, x ∈ old) : Installed p b m s slots :=
  ⟨bank.outside,fun d v h => bank.value d v (sub _ h),fun d v h => bank.aligned d v (sub _ h)⟩

theorem Installed.arguments (bank : Installed p b m s slots) (g : Geometry p b)
    (space : ActionSpace p slots)
    (first : t = written s (cell p b (actionArg p)) kind)
    (second : u = written t (cell p b (actionArg p + 8)) (BitVec.ofNat 64 n)) :
    Installed p b m u (argumentSlots p kind n slots) := by
  have one := bank.push g (i := actionArg p) (by cases p <;> decide)
    (by cases p <;> decide) (by
      intro d hd
      have h := space d hd
      unfold actionArg actionOut at *
      omega) first
  apply one.push g (by cases p <;> decide) (by cases p <;> decide) _ second
  intro d hd
  rcases List.mem_cons.mp hd with eq | h
  · change d = actionArg p at eq
    omega
  · have h := space d h
    unfold actionArg actionOut at *
    omega

theorem ListReady.transfer (ready : ListReady b m count n) (g : Geometry p b)
    (bank : Installed p b m s slots) : ListReady b s count n := by
  refine ⟨ready.enough,ready.aligned,ready.width,ready.multiple,?_,?_,?_⟩
  · have h : HeapFree.Registered.inside b.list b.actions 8 :=
      by simpa using g.headerRead (d := 0) (by decide)
    rw [sameWord g.list h (fun _ h => bank.list g h)]
    exact ready.size
  · have h : HeapFree.Registered.inside b.list (b.actions + 8) 8 := g.headerRead (d := 8) (by decide)
    rw [sameWord g.list h (fun _ h => bank.list g h)]
    exact ready.offset
  · have h : HeapFree.Registered.inside b.list (b.actions + 16) 8 := g.headerRead (d := 16) (by decide)
    rw [sameWord g.list h (fun _ h => bank.list g h)]
    exact ready.used

theorem Installed.actionData (bank : Installed p b m s (argumentSlots p kind n slots))
    (g : Geometry p b) (ready : ListReady b m count n) :
    ActionData p b s kind count n := by
  have fit := ready.enough
  have small := g.size
  have live := ready.transfer g bank
  have length := bank.value (actionArg p+8) (BitVec.ofNat 64 n) (by simp [argumentSlots])
  have eq : cell p b (actionArg p+8) = cell p b (actionArg p)+8 := by
    rw [cell,cell,BitVec.ofNat_add,BitVec.add_assoc]
    rfl
  rw [eq] at length
  refine ⟨⟨by change 24+count ≤ b.capacity;omega,ready.aligned,ready.width,ready.multiple⟩,
    fit,live.size,live.offset,live.used,bank.value _ _ (by simp [argumentSlots]),?_⟩
  rw [length,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)]

end Quic.StreamTell.Registered
