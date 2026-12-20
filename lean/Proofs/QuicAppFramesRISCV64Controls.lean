import Proofs.QuicAppFramesPublic
import Proofs.QuicAppFramesRISCV64Turn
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
set_option maxHeartbeats 500000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {ring : Load .linuxRV}

variable {q : Quic.AppFrames.State} {c : Control}


noncomputable def controlsLog (α : Type) (b : Buffers) (calls : Calls .linuxRV)
    (ring : Load .linuxRV) (r : Request) (q : Quic.AppFrames.State) :
    List (Observation (ControlLog α)) :=
  let q₁ := control r q .done
  let q₂ := control r q₁ .response
  let q₃ := control r q₂ .retire
  let q₄ := control r q₃ .data
  turnLog α b calls ring .done q ++
    (turnLog α b calls ring .response q₁ ++
    (turnLog α b calls ring .retire q₂ ++
    (turnLog α b calls ring .data q₃ ++ turnLog α b calls ring .streams q₄)))

theorem turnPublic (α : Type) (b : Buffers) (calls : Calls .linuxRV) (ring : Load .linuxRV)
    (k : Control) {q v : Quic.AppFrames.State} (same : Same q v) :
    turnLog α b calls ring k q = turnLog α b calls ring k v := by
  simp only [turnLog,same.flags,same.pending,same.length,same.gate]

theorem controlsPublic (α : Type) (b : Buffers) (calls : Calls .linuxRV)
    (ring : Load .linuxRV) (r : Request) (secret : UInt64)
    {q v : Quic.AppFrames.State} (same : Same q v) :
    controlsLog α b calls ring r q =
      controlsLog α b calls ring {r with challenge := secret} v := by
  have h₁ := same.control r secret .done
  have h₂ := h₁.control r secret .response
  have h₃ := h₂.control r secret .retire
  have h₄ := h₃.control r secret .data
  simp only [controlsLog]
  exact congr (congrArg List.append (turnPublic α b calls ring .done same))
    (congr (congrArg List.append (turnPublic α b calls ring .response h₁))
    (congr (congrArg List.append (turnPublic α b calls ring .retire h₂))
    (congr (congrArg List.append (turnPublic α b calls ring .data h₃))
      (turnPublic α b calls ring .streams h₄))))

theorem runControls (e : Loaded l a) (z : GateImage a ring) (put : PutImage a)
    (recImage : RecordImage a) (mark : MarkImage a) (rest : Children RAMMachine)
    (h : Scheduled l a s (guardEntry .done) q) :
    let r := readRequest a.b (bytes a a.initial)
    let log := controlsLog rest.Log a.b a.calls ring r q
    ∃ t, Route engine .linuxRV a.b (controlChildren a put ring rest) log s t ∧
      Scheduled l a t (controlEnd .streams) (controls r q) ∧
      ∀ charge, cost (controlCharge charge) log ≤ 1160 := by
  intro r log
  obtain ⟨_,p₁,h₁,c₁⟩ := turnControl e z put recImage mark rest .done h
  obtain ⟨_,p₂,h₂,c₂⟩ := turnControl e z put recImage mark rest .response h₁
  obtain ⟨_,p₃,h₃,c₃⟩ := turnControl e z put recImage mark rest .retire h₂
  obtain ⟨_,p₄,h₄,c₄⟩ := turnControl e z put recImage mark rest .data h₃
  obtain ⟨t,p₅,h₅,c₅⟩ := turnControl e z put recImage mark rest .streams h₄
  refine ⟨t,.append p₁ (.append p₂ (.append p₃ (.append p₄ p₅))),h₅,?_⟩
  intro charge
  unfold log controlsLog
  dsimp only
  rw [costAppend,costAppend,costAppend,costAppend]
  exact Nat.add_le_add (c₁ charge) (Nat.add_le_add (c₂ charge)
    (Nat.add_le_add (c₃ charge) (Nat.add_le_add (c₄ charge) (c₅ charge))))

end Quic.AppFrames.RISCV64
