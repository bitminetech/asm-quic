import Proofs.QuicOnAckARM64Pick

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

open Arm64
variable {s : Arm64.State}


def spaceRoute (α : Type) (a : Invocation os) (k : SpaceID) :
    List (Observation (Sum SpaceLog α)) :=
  [Observation.step (callEvent a.b k.call),.nested .space (.inl (pnTrace os.profile a.b k))]

theorem lookupSpace (e : Loaded l a) (z : SpaceImage a) (rest : Children Arm64.State)
    {q : Request} {m : Bytes} {slots : List (Nat × Address)} (k : SpaceID)
    (act : Active a q s (callOffset k.call))
    (bank : Installed os.profile a.b m (bytes s.mem) (spaceSlots (os := os) slots k))
    (fresh : ∀ d ∈ slots.map Prod.fst, 168+8 ≤ d ∨ d+8 ≤ 168)
    (arg : reg s 0 = (spaceIn os.profile a.b))
    (out : reg s 1 = (spaceOut os.profile a.b)) :
    ∃ t, Route engine os.profile a.b (spaceChildren a rest) (spaceRoute rest.Log a k) s t ∧
      Active a q t (callOffset k.call + 4) ∧
      Installed os.profile a.b m (bytes t.mem) ((168,k.offset)::slots) ∧ reg t 25 = reg s 25 := by
  obtain ⟨edge,child⟩ := enterSpace (k := k) e act bank arg out
  obtain ⟨t,call,ev⟩ := child.run e z rest
  exact ⟨t,.append (.block edge (callScope e k.call)) call,spaceBack act e fresh child ev⟩

def throughLog (α : Type) (a : Invocation os) (k : SpaceID) :
    List (Observation (Sum SpaceLog α)) :=
  ((enterLog a).map Observation.step ++ (pickLog os.profile a.b).map Observation.step) ++
    spaceRoute α a k

theorem throughSpace (e : Loaded l a) (z : SpaceImage a) (rest : Children Arm64.State)
    {q : Request} (input : Arguments a.b (bytes a.initial.mem) q) (nonempty : q.count ≠ 0)
    (k : SpaceID) (first : k.call = .choose) (key : q.space = k.value) :
    ∃ t, Route engine os.profile a.b (spaceChildren a rest) (throughLog rest.Log a k) a.initial t ∧
      Active a q t 92 ∧
      Installed os.profile a.b (bytes a.initial.mem) (bytes t.mem)
        ((168,k.offset)::frozen a q (bytes a.initial.mem)) ∧ reg t 25 = 0 := by
  obtain ⟨s,beg,bank,batch,act⟩ := enter e input (spaceChildren a rest)
  rw [if_neg nonempty] at act
  obtain ⟨u,prep,ready,before,zero,arg,out⟩ := pick e act bank batch key
  have off : callOffset k.call = 88 := by rw [first];rfl
  rw [← off] at ready
  rw [show (160 : Nat) = spaceInOffset os.profile by cases os <;> rfl] at before
  obtain ⟨t,call,back,slots,kept⟩ := lookupSpace e z rest (slots := frozen a q (bytes a.initial.mem))
    k ready before (by simp [frozen,saved]) arg out
  rw [off] at back
  exact ⟨t,.append (.append beg (.block prep (pickScope e))) call,back,slots,kept.trans zero⟩

end Quic.OnAck.ARM64
