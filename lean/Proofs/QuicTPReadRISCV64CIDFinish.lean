import Proofs.QuicTPReadRISCV64CheckCID
import Proofs.QuicTPReadEraseCID

noncomputable section
namespace Quic.TPRead.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.TPRead.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 4000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.Vget (relativeAddress)
open Quic.Put24.Contract (Profile)
variable {t : RAMMachine}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {k : Identity}


open Quic.RISCV64.WordRAM


variable {yes : Bool}

def cidFinishLog (b : Buffers) (k : Identity) (yes : Bool) : List Event :=
  toClearLog k b ++ zeroCIDLog k b ++ checkCIDLog k yes b ++
    if yes then resumeLoopLog b else []

theorem cidFinish (e : Loaded l a) (c : Children RAMMachine)
    (back : CIDBack l a s (cidOffset k+4) cur last wire q yes)
    (remaining : Remaining a.b (bytes a a.initial) last xs) :
    ∃ t, Route engine .linuxRV a.b c ((cidFinishLog a.b k yes).map Observation.step) s t ∧
      (if yes then LoopAt l a t 66 last xs q else AtError l a t) := by
  obtain ⟨u,r₀,start⟩ := toClear e c back
  obtain ⟨y,r₁,cleared,_⟩ := zeroCID k e c start
  obtain ⟨w,r₂,pos,finish⟩ := checkCID k e c cleared
  have ran := (r₀.append r₁).append r₂
  cases yes
  · simp only [cidFinishLog,Bool.false_eq_true,if_false,List.append_nil,List.map_append]
    exact ⟨w,ran,cur,wire,q,pos⟩
  · obtain ⟨t,r₃,loop⟩ := resumeLoop e c pos finish remaining
    simp only [cidFinishLog,if_true,List.map_append]
    exact ⟨t,ran.append r₃,loop⟩

def compareLog (α : Type) (b : Buffers) (k : Identity) (yes : Bool) (trace : CIDTrace) :
    List (Observation (Sum (List Quic.Vget.TraceEvent) (Sum CIDTrace α))) :=
  ((cidArgsLog k b ++ cidInvokeLog k b).map Observation.step ++
    [.nested .cid (.inr (.inl trace))]) ++ (cidFinishLog b k yes).map Observation.step

theorem compareCost {α : Type} (charge : α → Nat) (b : Buffers) (k : Identity)
    (yes : Bool) (trace : CIDTrace) :
    cost (decoderCharge (cidCharge charge)) (compareLog α b k yes trace) ≤ trace.length + 18 := by
  have call : cost (decoderCharge (cidCharge charge)) [.nested .cid (.inr (.inl trace))] = trace.length := by
    simp [cost,decoderCharge,cidCharge]
  rw [compareLog,costAppend,costAppend,costSteps,call,costSteps]
  have small : (cidArgsLog k b ++ cidInvokeLog k b).length +
      (cidFinishLog b k yes).length ≤ 18 := by
    cases k <;> cases yes <;> simp [cidArgsLog,cidInvokeLog,cidFinishLog,toClearLog,zeroCIDLog,
      checkCIDLog,resumeLoopLog,originalTestLog,originalOKLog,initialTestLog,initialOKLog,retryTestLog]
  omega

theorem compareCID (e : Loaded l a) (z : CIDGrant a) (rest : Children RAMMachine)
    (input : CIDInput l a s k cur last wire v q)
    (allowed : k.allowed (peerContext a) = true) (small : v.length ≤ 20)
    (remaining : Remaining a.b (bytes a a.initial) last xs) :
    let answer := matchesID (k.expected (peerContext a)) v
    ∃ t mid, CIDArrived a mid k cur last wire v q ∧
      Route engine .linuxRV a.b (decodedChildren a (cidChildren a rest))
        (compareLog rest.Log a.b k answer (cidTrace a k mid)) s t ∧
      (if answer then LoopAt l a t 66 last xs q else AtError l a t) ∧
      (cidTrace a k mid).length ≤ 10 * v.length + 21 := by
  let c := decodedChildren a (cidChildren a rest)
  obtain ⟨u,r₀,args⟩ := passCID e c input small
  obtain ⟨mid,r₁,h⟩ := arriveCID e c args
  obtain ⟨y,r₂,bound,back⟩ := h.execute e z rest allowed small
  obtain ⟨t,r₃,pos⟩ := cidFinish e c back remaining
  refine ⟨t,mid,h,?_,pos,bound⟩
  rw [compareLog,List.map_append]
  exact ((r₀.append r₁).append r₂).append r₃

end Quic.TPRead.RISCV64
