import Proofs.QuicFramesOutRISCV64RegularCost
import Proofs.QuicFramesOutRISCV64Suffix

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {α : Type}

open Quic.StreamFrame.Registered (Placed)
open Quic.StreamFree.Registered (wordAt)

noncomputable def closingTrace (α : Type) (a : Invocation) :
    List (Observation (Sum SpaceLog (Sum PutLog α))) :=
  if deferClose a.b then (deferredLog a).map Observation.step
  else if a.b.flags &&& 1024 ≠ 0 ∧ a.b.space ≠ 2 then earlyTrace (Sum PutLog α) a
  else regularTrace α a

theorem closingReturn (e : Loaded l a) (z : SpaceImage a) (v : PutImage a)
    (rest : Children RAMMachine) (hp : a.b.phase = 3) :
    ∃ t, Returned a (spaceChildren a (varintChildren a v rest)) (closingTrace rest.Log a) t := by
  unfold closingTrace
  split
  next skip =>
    obtain ⟨t,ret,_⟩ := deferred e (spaceChildren a (varintChildren a v rest)) hp skip
    exact ⟨t,ret⟩
  next ready =>
    split
    next early =>
      obtain ⟨t,ret,_⟩ := earlyReturn e z (varintChildren a v rest) hp ready early.1 early.2
      exact ⟨t,ret⟩
    next late =>
      have normal : regular a.b := by
        by_cases app : a.b.flags &&& 1024 = 0
        · exact .inl app
        · exact .inr (Classical.byContradiction (fun ne => late ⟨app,ne⟩))
      obtain ⟨t,ret,_⟩ := regularReturn e z v rest hp ready normal
      exact ⟨t,ret⟩

theorem closingEqual (α : Type) {d : Invocation} (same : a.b = d.b) :
    closingTrace α a = closingTrace α d := by
  unfold closingTrace
  rw [same,deferredEqual same,earlyEqual _ same,regularEqual _ same]

theorem closingBound (charge : α → Nat) (a : Invocation) :
    cost (spaceCharge (varintCharge charge)) (closingTrace α a) ≤ 288 := by
  unfold closingTrace
  split
  · rw [costSteps];exact Nat.le_trans (deferredBound a) (by decide)
  · split
    · exact Nat.le_trans (earlyBound _ a) (by decide)
    · exact regularBound _ a

end Quic.FramesOut.RISCV64
