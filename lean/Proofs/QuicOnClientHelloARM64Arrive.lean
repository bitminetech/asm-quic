import Proofs.QuicOnClientHelloARM64Dispatch

namespace Quic.OnClientHello.ARM64
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

open Quic.TPRead (Wire)
open Quic.OnEE (extension extension_span malformed)
variable {q : Offers} {mark cur : Address} {wire payload xs : Wire} {tag : Nat}

def arriveLog (p : Profile) (b : Buffers) (cur : Address) (tag : Nat) (α : Type) :=
  extensionLog p b cur α ++ (dispatchLog p b tag).map Observation.step

theorem arriveExtension (e : Loaded l a) (z : DecoderImage a) (rest : Children Arm64.State)
    (h : LoopAt a s 660 cur wire q mark)
    (read : OnEE.extension wire = some (tag,payload,xs)) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
      (arriveLog os.profile a.b cur tag rest.Log) s t ∧
      PayloadAt a t (handlerOffset tag) (cur+4) payload xs q mark tag := by
  obtain ⟨u,pre,ready⟩ := readExtension e z rest h read
  obtain ⟨t,post,done⟩ := dispatch e (decodedChildren a rest) ready (tagBound read)
  exact ⟨_,pre.append post,done⟩

theorem ignoreExtension (e : Loaded l a) (z : DecoderImage a) (rest : Children Arm64.State)
    (h : LoopAt a s 660 cur wire q mark)
    (read : OnEE.extension wire = some (tag,payload,xs)) (skip : tag ∉ [43,10,51,13,16,57]) :
    ∃ t, Route engine os.profile a.b (decodedChildren a rest)
      (arriveLog os.profile a.b cur tag rest.Log) s t ∧
      LoopAt a t 660 (endOf (cur+4) payload) xs q mark := by
  obtain ⟨t,run,done⟩ := arriveExtension e z rest h read
  have dest : handlerOffset tag = 660 := by
    simp at skip
    simp [handlerOffset,skip]
  rw [dest] at done
  exact ⟨t,run,done.loop⟩

theorem arriveCost {α : Type} (p : Profile) (b : Buffers) (cur : Address) (tag : Nat) (count : α → Nat) :
    cost (wordCharge count) (arriveLog p b cur tag α) ≤ 160 := by
  rw [arriveLog,costAppend,costSteps]
  have pre : cost (wordCharge count) (extensionLog p b cur α) ≤ 146 := by
    simp only [extensionLog,extensionHeaderLog,readTagLog,readLengthLog,safeLog,
      fieldLog,decodeLog,costAppend,costSteps,costNested,wordCharge]
    exact Nat.le_of_ble_eq_true rfl
  have := dispatchCost p b tag
  omega

theorem malformedCost {α : Type} (p : Profile) (b : Buffers) (cur : Address) (size : Nat) (count : α → Nat) :
    cost (wordCharge count) (malformedLog p b cur size α) ≤ 160 := by
  unfold malformedLog
  repeat' split
  all_goals
    simp only [extensionHeaderLog,readTagLog,readLengthLog,safeLog,fieldLog,decodeLog,
      costAppend,costSteps,costNested,wordCharge]
    exact Nat.le_of_ble_eq_true rfl

end Quic.OnClientHello.ARM64
