import Proofs.QuicOnClientHelloRISCV64Dispatch

noncomputable section
namespace Quic.OnClientHello.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnClientHello.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.TPRead (Wire)
open Quic.OnEE (extension extension_span malformed)
variable {q : Offers} {mark cur : Address} {wire payload xs : Wire} {tag : Nat}

def arriveLog (b : Buffers) (cur : Address) (tag : Nat) (α : Type) :=
  extensionLog b cur α ++ (dispatchLog b tag).map Observation.step

theorem arriveExtension (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    (h : LoopAt l a s 458 cur wire q mark)
    (read : OnEE.extension wire = some (tag,payload,xs)) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
      (arriveLog a.b cur tag rest.Log) s t ∧
      PayloadAt l a t (handlerOffset tag) (cur+4) payload xs q mark tag := by
  obtain ⟨u,pre,ready⟩ := readExtension e z rest h read
  obtain ⟨t,post,done⟩ := dispatch e (decodedChildren a rest) ready (tagBound read)
  exact ⟨_,pre.append post,done⟩

theorem ignoreExtension (e : Loaded l a) (z : DecoderImage a) (rest : Children RAMMachine)
    (h : LoopAt l a s 458 cur wire q mark)
    (read : OnEE.extension wire = some (tag,payload,xs)) (skip : tag ∉ [43,10,51,13,16,57]) :
    ∃ t, Route engine .linuxRV a.b (decodedChildren a rest)
      (arriveLog a.b cur tag rest.Log) s t ∧
      LoopAt l a t 458 (endOf (cur+4) payload) xs q mark := by
  obtain ⟨t,run,done⟩ := arriveExtension e z rest h read
  have dest : handlerOffset tag = 458 := by
    simp at skip
    simp [handlerOffset,skip]
  rw [dest] at done
  exact ⟨t,run,done.loop⟩

theorem arriveCost {α : Type} (b : Buffers) (cur : Address) (tag : Nat) (count : α → Nat) :
    cost (wordCharge count) (arriveLog b cur tag α) ≤ 160 := by
  rw [arriveLog,costAppend,costSteps]
  have pre : cost (wordCharge count) (extensionLog b cur α) ≤ 146 := by
    simp only [extensionLog,extensionHeaderLog,readTagLog,readLengthLog,safeLog,
      fieldLog,decodeLog,costAppend,costSteps,costNested,wordCharge]
    exact Nat.le_of_ble_eq_true rfl
  have := dispatchCost b tag
  omega

theorem malformedCost {α : Type} (b : Buffers) (cur : Address) (size : Nat) (count : α → Nat) :
    cost (wordCharge count) (malformedLog b cur size α) ≤ 160 := by
  unfold malformedLog
  repeat' split
  all_goals
    simp only [extensionHeaderLog,readTagLog,readLengthLog,safeLog,fieldLog,decodeLog,
      costAppend,costSteps,costNested,wordCharge]
    exact Nat.le_of_ble_eq_true rfl

end Quic.OnClientHello.RISCV64
