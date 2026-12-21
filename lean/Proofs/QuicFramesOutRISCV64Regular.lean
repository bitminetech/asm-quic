import Proofs.QuicFramesOutRISCV64EarlyCost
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

noncomputable def regularTrace (α : Type) (a : Invocation) :=
  ((((closePrefix a).map Observation.step ++
    (errorTrace α a.b).map (relabel (Sum.inr (α := SpaceLog)))) ++
    (errorCopyLog a.b 1).map Observation.step) ++
    (suffixLog a.b (closeBody a.b).length).map Observation.step) ++
    afterEmission (Sum PutLog α) a

theorem regularReturn (e : Loaded l a) (z : SpaceImage a) (v : PutImage a) (rest : Children RAMMachine)
    (hp : a.b.phase = 3) (ready : ¬ deferClose a.b) (normal : regular a.b) :
    ∃ t, Returned a (spaceChildren a (varintChildren a v rest)) (regularTrace rest.Log a) t ∧
      (wordAt (bytes a t) a.b.report).toNat = (closeBody a.b ++ closeEnd a.b).length ∧
      Quic.StreamRead.snapshot (byteView (bytes a t)) a.b.cursor (closeBody a.b ++ closeEnd a.b).length =
        closeBody a.b ++ closeEnd a.b := by
  let c := spaceChildren a (varintChildren a v rest)
  have pending : a.b.flags &&& 512 ≠ 0 := fun bad => ready (.inl bad)
  have fit : 24 ≤ 1184 - a.b.start := Nat.le_of_not_lt (fun bad => ready (.inr bad))
  have room : a.b.start + 1 + (VarField.error.encoded a.b).length ≤ 1184 := by
    have := VarField.error.small a.b
    omega
  obtain ⟨u,first,h⟩ := enterClose e c hp ready
  obtain ⟨w,m,step,out,tag⟩ := throughError e v rest h normal (by omega)
  have allowed : OnlyCalls (fun k => k = .varint) (errorTrace rest.Log a.b) := by
    unfold errorTrace
    refine OnlyCalls.append (OnlyCalls.steps _ _) ?_
    intro k x hx
    simp at hx
    exact hx.1
  have run := step.liftCalls (d := c) Sum.inr allowed
    (by rintro k rfl s t;exact Iff.rfl) (by rintro k rfl s t x h;exact h)
  obtain ⟨r,m',copied,scope,act,bank,value,dest⟩ := transferError e out room
  have body : Placed (bytes a a.initial) m' (a.b.atByte 0) (closeBody a.b) :=
    placedAppend e.geometry tag value (by simp;omega)
  have len : (closeBody a.b).length = 1 + (VarField.error.encoded a.b).length := List.length_append
  obtain ⟨s,finish,emitted⟩ := suffix e c (by exact act) (by rw [len];exact dest) bank body normal fit
  obtain ⟨t,ret⟩ := closeReturn e z (varintChildren a v rest) hp ready
    (((first.append run).append (.block copied scope)).append finish) emitted
  have wire : (result a).app.wire = closeBody a.b ++ closeEnd a.b := by
    rw [result,lastResult hp pending fit]
    split <;> exact normalWire normal
  have report := ret.delivered.report
  have output := ret.delivered.output
  rw [wire] at report output
  exact ⟨t,ret,report,output⟩

theorem regularEqual (α : Type) {d : Invocation} (same : a.b = d.b) :
    regularTrace α a = regularTrace α d := by
  unfold regularTrace closePrefix phaseTrace startLog afterEmission exitLog
  rw [same]
  rfl

end Quic.FramesOut.RISCV64
