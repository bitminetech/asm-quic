import Proofs.QuicAppFramesX86Visit
namespace Quic.AppFrames.X86_64
open X86
open Quic.Baseline Quic.AppFrames.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load os.profile}

variable {q : Quic.AppFrames.State} {c : Control}


open Quic.StreamFree.Registered (wordAt)
variable {x : Slot} {m : Bytes} {n : Nat} {next id : Address}

def throughIndexLog (α : Type) (p : Profile) (b : Buffers) (calls : Calls p) (x : Slot) : List (Observation (Sum IndexLog α)) :=
  (testIndexLog p b).map Observation.step ++
  ((indexSetupLog p b).map Observation.step ++
    ([callEvent p b .lookup].map Observation.step ++
      ([.nested .index (.inl (indexLog p b calls))] ++
        (visitLog p b x).map Observation.step)))

theorem throughIndexCost {α : Type} (charge : α → Nat) (p : Profile) (b : Buffers) (calls : Calls p) (x : Slot) :
    cost (indexCharge charge) (throughIndexLog α p b calls x) = 22 := by
  cases p <;> rfl

theorem endIndex (e : Loaded l a) (c : Children Cpu)
    (h : AtIndex a s m n 0xffffffffffffffff) :
    ∃ t, Route engine os.profile a.b c ((testIndexLog os.profile a.b).map Observation.step) s t ∧
      Active a t 1023 n ∧ Installed os.profile a.b m (bytes t.mem) (dataSlots a) := by
  obtain ⟨t,path,mem,_,act⟩ := testIndex e h.1 h.2
  have bank := h.2.tail
  refine ⟨t,.block path (testIndexScope e h.2),act,?_⟩
  rw [mem]
  exact bank

theorem throughIndex (e : Loaded l a) (z : IndexImage a) (rest : Children Cpu)
    (hx : x ∈ a.b.slots) (h : AtIndex a s m n (BitVec.ofNat 64 x.index.toNat))
    (val : wordAt m (tablePtr a.b) = BitVec.ofNat 64 a.b.table)
    (link : wordAt m (a.b.stream x.index+24) = next)
    (field : wordAt m (a.b.stream x.index+32) = id) :
    ∃ t, Route engine os.profile a.b (indexChildren a rest)
      (throughIndexLog rest.Log os.profile a.b a.calls x) s t ∧
      Active a t (if id = 0xffffffffffffffff then 867 else 934) n ∧
      Installed os.profile a.b m (bytes t.mem) ((64,next)::dataSlots a) ∧
      t.regs.rax = a.b.stream x.index := by
  obtain ⟨u,test,mem,arg,act⟩ := testIndex e h.1 h.2
  have finite : BitVec.ofNat 64 x.index.toNat ≠ 0xffffffffffffffff := by
    intro eq
    have small := UInt32.toNat_lt x.index
    have big := congrArg BitVec.toNat eq
    rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt (by omega)] at big
    change x.index.toNat = 18446744073709551615 at big
    omega
  rw [if_neg finite] at act
  have bank : Installed os.profile a.b m (bytes u.mem) (dataSlots a) := by
    rw [mem]
    exact h.2.tail
  obtain ⟨v,setup,before,scope⟩ := setupLookup e x act bank arg
  obtain ⟨path,live⟩ := enterLookup e z before
  obtain ⟨w,run,done⟩ := runIndex e z rest live hx val
  obtain ⟨active,slots⟩ := before.back e live done
  obtain ⟨t,read,final,kept,ptr,safe⟩ := visit e hx active slots link field
  exact ⟨t,.append (.block test (testIndexScope e h.2))
    (.append (.block setup scope)
      (.append (.block path (callScope e .lookup)) (.append run (.block read safe)))),
    final,kept,ptr⟩

end Quic.AppFrames.X86_64
