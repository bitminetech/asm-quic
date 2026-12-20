import Proofs.QuicAppFramesRISCV64Visit
noncomputable section
namespace Quic.AppFrames.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.AppFrames.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.AppFrames.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {x : Slot} {m : Bytes} {n : Nat} {next id : Address}

def throughIndexLog (α : Type) (b : Buffers) (calls : Calls .linuxRV) (x : Slot) : List (Observation (Sum IndexLog α)) :=
  (testIndexLog b).map Observation.step ++
  ((indexSetupLog b).map Observation.step ++
    ([callEvent b .lookup].map Observation.step ++
      ([.nested .index (.inl (indexLog .linuxRV b calls))] ++
        (visitLog b x).map Observation.step)))

theorem throughIndexCost {α : Type} (charge : α → Nat) (b : Buffers) (calls : Calls .linuxRV) (x : Slot) :
    cost (indexCharge charge) (throughIndexLog α b calls x) = 22 := by
  rfl

theorem endIndex (e : Loaded l a) (c : Children RAMMachine)
    (h : AtIndex l a s m n 0xffffffffffffffff) :
    ∃ t, Route engine .linuxRV a.b c ((testIndexLog a.b).map Observation.step) s t ∧
      Active l a t 732 n ∧ Installed .linuxRV a.b m (bytes a t) (dataSlots a) := by
  obtain ⟨t,path,mem,_,act⟩ := testIndex e h.1 h.2.2
  have bank := h.2.1
  refine ⟨t,.block path (testIndexScope e),act,?_⟩
  rw [bytes_mem_congr mem]
  exact bank

theorem throughIndex (e : Loaded l a) (z : IndexImage a) (rest : Children RAMMachine)
    (hx : x ∈ a.b.slots) (h : AtIndex l a s m n (BitVec.ofNat 64 x.index.toNat))
    (val : wordAt m (tablePtr a.b) = BitVec.ofNat 64 a.b.table)
    (link : wordAt m (a.b.stream x.index+24) = next)
    (field : wordAt m (a.b.stream x.index+32) = id) :
    ∃ t, Route engine .linuxRV a.b (indexChildren a rest)
      (throughIndexLog rest.Log a.b a.calls x) s t ∧
      Active l a t (if id = 0xffffffffffffffff then 640 else 680) n ∧
      Installed .linuxRV a.b m (bytes a t) (dataSlots a) ∧
      HasWord t 22 next ∧ HasWord t 10 (a.b.stream x.index) := by
  obtain ⟨u,test,mem,arg,act⟩ := testIndex e h.1 h.2.2
  have finite : BitVec.ofNat 64 x.index.toNat ≠ 0xffffffffffffffff := by
    intro eq
    have small := UInt32.toNat_lt x.index
    have big := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at big
    change x.index.toNat = 18446744073709551615 at big
    omega
  rw [if_neg finite] at act
  have bank : Installed .linuxRV a.b m (bytes a u) (dataSlots a) := by
    rw [bytes_mem_congr mem]
    exact h.2.1
  obtain ⟨v,setup,before,scope⟩ := setupLookup e x act bank arg
  obtain ⟨path,live⟩ := enterLookup e z before
  obtain ⟨w,run,done⟩ := runIndex e z rest live hx val
  obtain ⟨active,slots⟩ := before.back e live done
  obtain ⟨t,read,final,kept,savedNext,ptr,safe⟩ := visit e hx active slots link field
  exact ⟨t,.append (.block test (testIndexScope e))
    (.append (.block setup scope)
      (.append (.block path (callScope e .lookup)) (.append run (.block read safe)))),
    final,kept,savedNext,ptr⟩

end Quic.AppFrames.RISCV64
