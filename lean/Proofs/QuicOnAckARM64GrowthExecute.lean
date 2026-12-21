import Proofs.QuicOnAckARM64GrowthCore

namespace Quic.OnAck.ARM64
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {row : Receipt}


open CCAckedRFC.ARM64 (expectedTrace NormalReturn referenceMemory LoadedEntry)
open CCAcked.ARM64 (Fetched)
abbrev GrowthLog := List CCAcked.TraceEvent

theorem growthEqual (os : OS) :
    Quic.Baseline.Equal (CCAckedRFC.ARM64.requirementsFor (growthOS os)) := by
  cases os with
  | linux => exact CCAckedRFC.ARM64.linux_equal
  | windows => exact CCAckedRFC.ARM64.windows_equal
  | macos => exact CCAckedRFC.ARM64.macos_equal

def GrowthRun (a : Invocation os) (s : Arm64.State) (es : GrowthLog) (t : Arm64.State) :=
  LoadedEntry (growthOS os) (growthLoad (a.calls (Call.grow.index os.profile))) s ∧
    es = expectedTrace (a.b.child .growth) s ∧
    Fetched (CCAckedRFC.ARM64.program (a.b.child .growth)) s es t

def growthChildren (a : Invocation os) (rest : Children Arm64.State) : Children Arm64.State where
  Log := Sum GrowthLog rest.Log
  run k s t := match k with
    | .growth => growthRaw a.b s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .growth,.inl es => GrowthRun a s es t
    | .growth,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

theorem growthUniqueReturn {t u : Arm64.State} {b : Buffers}
    (h : growthRaw b s t) (k : growthRaw b s u) : t = u := by
  obtain ⟨_,stopped,path⟩ := h
  obtain ⟨_,done,run⟩ := k
  exact growthUnique path run stopped done

theorem AtGrowth.execute (h : AtGrowth a m slots row s) (e : Loaded l a) (code : GrowthImage a) :
    ∃ t, growthRaw a.b s t ∧ GrowthRun a s (expectedTrace (a.b.child .growth) s) t ∧
      NormalReturn s t ∧ t.mem = referenceMemory s ∧
      (expectedTrace (a.b.child .growth) s).length ≤ 803 := by
  have ready := h.entry e code
  have total : CCAckedRFC.ARM64.LoadedContract (growthOS os) := (growthEqual os).callingConvention.2.1
  obtain ⟨t,run,mem,abi,_,bound⟩ := total _ s ready
  rw [growthTarget e] at run bound
  exact ⟨t,⟨_,growthStops _ _,run⟩,⟨ready,rfl,run⟩,abi,mem,Nat.le_trans bound (by decide)⟩

end Quic.OnAck.ARM64
