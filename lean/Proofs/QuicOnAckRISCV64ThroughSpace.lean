import Proofs.QuicOnAckRISCV64Pick

noncomputable section
namespace Quic.OnAck.RISCV64
variable {prior : Quic.RISCV64.LinuxRAM.RAMMachine}
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


def spaceRoute (α : Type) (a : Invocation) (k : SpaceID) :
    List (Observation (Sum SpaceLog α)) :=
  [Observation.step (callEvent a.b k.call),.nested .space (.inl (pnTrace a.b k))]

theorem lookupSpace (e : Loaded l a) (z : SpaceImage a) (rest : Children RAMMachine)
    {q : Request} {m : Bytes} {slots : List (Nat × Address)} (k : SpaceID)
    (act : Active (origin := prior) l a q s (callOffset k.call))
    (bank : Installed .linuxRV a.b m (bytes a s) (spaceSlots slots k))
    (fresh : ∀ d ∈ slots.map Prod.fst, 184+8 ≤ d ∨ d+8 ≤ 184)
    (arg : HasWord s 10 (spaceIn .linuxRV a.b))
    (out : HasWord s 11 (spaceOut .linuxRV a.b)) :
    ∃ t, Route engine .linuxRV a.b (spaceChildren a rest) (spaceRoute rest.Log a k) s t ∧
      Active (origin := prior) l a q t (callOffset k.call + 4) ∧
      Installed .linuxRV a.b m (bytes a t) ((184,k.offset)::slots) ∧ (∀ v, HasWord s 23 v → HasWord t 23 v) := by
  obtain ⟨edge,child⟩ := enterSpace (k := k) e z act bank arg out
  obtain ⟨t,call,ev⟩ := child.run e z rest
  exact ⟨t,.append (.block edge (callScope e k.call)) call,spaceBack act e fresh child ev⟩

def throughLog (α : Type) (a : Invocation) (k : SpaceID) :
    List (Observation (Sum SpaceLog α)) :=
  ((enterLog a).map Observation.step ++ (pickLog a.b).map Observation.step) ++
    spaceRoute α a k

theorem throughSpace (e : Loaded l a) (z : SpaceImage a) (rest : Children RAMMachine)
    {q : Request} (input : Arguments a.b (bytes a a.initial) q) (nonempty : q.count ≠ 0)
    (k : SpaceID) (first : k.call = .choose) (key : q.space = k.value) :
    ∃ t, Route engine .linuxRV a.b (spaceChildren a rest) (throughLog rest.Log a k) a.initial t ∧
      Active l a q t 80 ∧
      Installed .linuxRV a.b (bytes a a.initial) (bytes a t)
        ((184,k.offset)::frozen a q (bytes a a.initial)) ∧ HasWord t 23 0 := by
  obtain ⟨s,beg,bank,batch,act⟩ := enter e input (spaceChildren a rest)
  rw [if_neg nonempty] at act
  obtain ⟨u,prep,ready,before,zero,arg,out⟩ := pick e act bank batch key
  have off : callOffset k.call = 76 := by rw [first];rfl
  rw [← off] at ready
  obtain ⟨t,call,back,slots,kept⟩ := lookupSpace e z rest (slots := frozen a q (bytes a a.initial))
    k ready before (by simp [frozen,saved]) arg out
  rw [off] at back
  exact ⟨t,.append (.append beg (.block prep (pickScope e))) call,back,slots,kept 0 zero⟩

end Quic.OnAck.RISCV64
