import Proofs.QuicStreamOutRISCV64DeleteBack

noncomputable section
namespace Quic.StreamOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.StreamOut.Registered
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

variable {m : Bytes} {n : Nat}
open Quic.Put24.Contract (Profile)

open Quic.StreamFree.Registered (wordAt)


variable {q : Quic.StreamOut.State}

def deleteJump (b : Buffers) : Event := ⟨address b.entry 724,fetchWidth (address b.entry 724) 724,[]⟩

theorem returnLoss (e : Loaded l a) (src : DataAt l a s 724 q) :
    ∃ t, Path engine .linuxRV a.b [deleteJump a.b] s t ∧
      DataAt l a t 654 q ∧ Scoped .linuxRV a.b [deleteJump a.b] := by
  have h := src.1
  obtain ⟨ran,back⟩ := one_jal e h.atSite (dest := 654) (by decide +kernel)
    (inst724 s (e.controls _ h.atSite.frame).2.1) (-70) rfl
    (by unfold address;rw [BitVec.add_assoc];rfl) (by decide)
  refine ⟨_,?_,src.step (h.jumpNext back) rfl,?_⟩
  · rw [deleteJump,e.located.entry];exact ran.path
  have fw : 0 < fetchWidth (address a.b.entry 724) 724 ∧ fetchWidth (address a.b.entry 724) 724 ≤ 4 := by
    unfold fetchWidth;split <;> decide
  exact .cons (e.geometry.observed (d := 724)
    (by change 724 + _ ≤ 1040;omega) fw.1 noAccess) .empty

noncomputable def deletePath (α : Type) (a : Invocation) (count : Nat) :
    List (Observation (Sum RemoveLog α)) :=
  (deleteSetupLog a.b).map Observation.step ++
    ([.step (callEvent a.b .remove)] ++
      ([.nested .remove (.inl (deleteLog a count))] ++ [.step (deleteJump a.b)]))

theorem deleteCost {α : Type} (charge : α → Nat) (a : Invocation) {count : Nat}
    (pos : 0 < count) (fit : count ≤ 4) :
    cost (removeCharge charge) (deletePath α a count) ≤ 57 := by
  have bound := deleteLog_bound a pos fit
  change 1+(1+(1+(1+(1+(1+((deleteLog a count).length + (1+0))))))) ≤ 57
  omega

theorem throughDelete (e : Loaded l a) (z : RemoveImage a) (rest : Children RAMMachine)
    (src : DataAt l a s 708 q) (pos : 0 < q.losses.count) (fit : q.losses.count ≤ 4) :
    ∃ t, Route engine .linuxRV a.b (removeChildren a rest)
      (deletePath rest.Log a q.losses.count) s t ∧ DataAt l a t 654 (deleteHead q) := by
  obtain ⟨active,m,bank,data⟩ := src
  obtain ⟨v,setup,ready,scope⟩ := setupDelete e active bank
  obtain ⟨step,grant⟩ := enterDelete e z ready
  obtain ⟨u,run,cert,unique,effect,back⟩ := ready.run (q := q) e z rest data.losses pos fit grant
  obtain ⟨saved,after⟩ := effect.post e.geometry grant.saved data pos fit
  obtain ⟨t,jump,endAt,bound⟩ := returnLoss (q := deleteHead q) e ⟨back,_,saved,after⟩
  have present : used .linuxRV .remove := by unfold used;decide +kernel
  refine ⟨t,?_,endAt⟩
  exact .append (.block setup scope) (.append (.block step (callScope e .remove))
    (.append (.call .remove present grant.pc run cert unique) (.block jump bound)))

end Quic.StreamOut.RISCV64
