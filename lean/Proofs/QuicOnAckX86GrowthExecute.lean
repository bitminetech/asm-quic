import Expected.QuicOnAckX86GrowthExecute
import Proofs.QuicOnAckX86GrowthCore

namespace Quic.OnAck.X86_64
open X86
open Quic.Baseline Quic.OnAck.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 6000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Cpu}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

variable {slots : List (Nat × Address)} {row : Receipt}

open CCAckedRFC.X86_64 (expectedTrace Fetched NormalReturn referenceMemory LoadedEntry)
theorem growthEqual (os : OS) :
    Quic.Baseline.Equal (CCAckedRFC.X86_64.requirementsFor (growthOS os)) := by
  cases os with
  | linux => exact CCAckedRFC.X86_64.linux_equal
  | windows => exact CCAckedRFC.X86_64.windows_equal
  | macos => exact CCAckedRFC.X86_64.macos_equal

theorem growthUniqueReturn {t u : Cpu} {b : Buffers}
    (h : growthRaw b s t) (k : growthRaw b s u) : t = u := by
  obtain ⟨_,stopped,path⟩ := h
  obtain ⟨_,done,run⟩ := k
  exact growthUnique path run stopped done

theorem AtGrowth.execute (h : AtGrowth a m slots row s) (e : Loaded l a) (code : GrowthImage a) :
    ∃ t, growthRaw a.b s t ∧ GrowthRun a s (expectedTrace (a.b.child .growth) s) t ∧
      NormalReturn s t ∧ t.mem = referenceMemory s ∧
      (expectedTrace (a.b.child .growth) s).length ≤ 803 := by
  have ready := h.entry e code
  have total : CCAckedRFC.X86_64.LoadedContract (growthOS os) := (growthEqual os).callingConvention.2.1
  obtain ⟨t,run,mem,abi,_,bound⟩ := total _ s ready
  rw [growthTarget e] at run bound
  exact ⟨t,⟨_,growthStops _ _,run⟩,⟨ready,rfl,run⟩,abi,mem,Nat.le_trans bound (by decide)⟩

end Quic.OnAck.X86_64
