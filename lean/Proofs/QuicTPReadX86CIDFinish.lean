import Proofs.QuicTPReadX86CheckCID
import Proofs.QuicTPReadEraseCID

namespace Quic.TPRead.X86_64
open X86
open Quic.Baseline Quic.TPRead.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.X86_64 (read_word)
variable {s : Cpu}

open Quic.Vget (relativeAddress)
open Quic.TPWrite.X86_64 (byteRead)
variable {t : Cpu}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}

variable {k : Identity}



variable {yes : Bool}

def cidFinishLog (p : Profile) (b : Buffers) (k : Identity) (yes : Bool) : List Event :=
  toClearLog k b ++ zeroCIDLog p b ++ checkCIDLog p b ++
    if yes then resumeLoopLog p b else []

theorem cidFinish (e : Loaded l a) (c : Children Cpu)
    (back : CIDBack a s (cidOffset k+5) cur last wire q yes)
    (remaining : Remaining a.b (bytes a.initial.mem) last xs) :
    ∃ t, Route engine os.profile a.b c ((cidFinishLog os.profile a.b k yes).map Observation.step) s t ∧
      (if yes then LoopAt a t 108 last xs q else AtError a t) := by
  obtain ⟨u,r₀,start⟩ := toClear e c back
  obtain ⟨y,r₁,cleared,_⟩ := zeroCID e c start
  obtain ⟨w,r₂,pos,finish⟩ := checkCID e c cleared
  have ran := (r₀.append r₁).append r₂
  cases yes
  · simp only [cidFinishLog,Bool.false_eq_true,if_false,List.append_nil,List.map_append]
    exact ⟨w,ran,cur,wire,q,pos⟩
  · obtain ⟨t,r₃,loop⟩ := resumeLoop e c pos finish remaining
    simp only [cidFinishLog,if_true,List.map_append]
    exact ⟨t,ran.append r₃,loop⟩

def compareLog (α : Type) (p : Profile) (b : Buffers) (k : Identity) (yes : Bool) (trace : CIDTrace) :
    List (Observation (Sum (List Quic.Vget.TraceEvent) (Sum CIDTrace α))) :=
  ((cidArgsLog k b ++ cidInvokeLog k p b).map Observation.step ++
    [.nested .cid (.inr (.inl trace))]) ++ (cidFinishLog p b k yes).map Observation.step

theorem compareCost {α : Type} (charge : α → Nat) (p : Profile) (b : Buffers) (k : Identity)
    (yes : Bool) (trace : CIDTrace) :
    cost (decoderCharge (cidCharge charge)) (compareLog α p b k yes trace) ≤ trace.length + 18 := by
  have call : cost (decoderCharge (cidCharge charge)) [.nested .cid (.inr (.inl trace))] = trace.length := by
    simp [cost,decoderCharge,cidCharge]
  rw [compareLog,costAppend,costAppend,costSteps,call,costSteps]
  have small : (cidArgsLog k b ++ cidInvokeLog k p b).length +
      (cidFinishLog p b k yes).length ≤ 18 := by
    cases k <;> cases yes <;> simp [cidArgsLog,cidInvokeLog,cidFinishLog,toClearLog,zeroCIDLog,
      checkCIDLog,resumeLoopLog]
  omega

theorem compareCID (e : Loaded l a) (z : CIDGrant a) (rest : Children Cpu)
    (input : CIDInput a s k cur last wire v q)
    (allowed : k.allowed (peerContext a) = true) (small : v.length ≤ 20)
    (remaining : Remaining a.b (bytes a.initial.mem) last xs) :
    let answer := matchesID (k.expected (peerContext a)) v
    ∃ t mid, CIDArrived a mid k cur last wire v q ∧
      Route engine os.profile a.b (decodedChildren a (cidChildren a rest))
        (compareLog rest.Log os.profile a.b k answer (cidTrace a k mid)) s t ∧
      (if answer then LoopAt a t 108 last xs q else AtError a t) ∧
      (cidTrace a k mid).length ≤ 10 * v.length + 21 := by
  let c := decodedChildren a (cidChildren a rest)
  obtain ⟨u,r₀,args⟩ := passCID e c input small
  obtain ⟨mid,r₁,h⟩ := arriveCID e c args z.entry small
  obtain ⟨y,r₂,bound,back⟩ := h.execute e z rest allowed small
  obtain ⟨t,r₃,pos⟩ := cidFinish e c back remaining
  refine ⟨t,mid,h,?_,pos,bound⟩
  rw [compareLog,List.map_append]
  exact ((r₀.append r₁).append r₂).append r₃

end Quic.TPRead.X86_64
