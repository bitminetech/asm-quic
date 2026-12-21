import Proofs.QuicOnAckX86SampleWrites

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

variable {slots : List (Nat × Address)} {v w : Address}


open RTTSample.X86_64 (expectedTrace Fetched NormalReturn referenceMemory LoadedEntry)
abbrev SampleLog := List RTTSample.TraceEvent

theorem sampleEqual (os : OS) :
    Quic.Baseline.Equal (RTTSample.X86_64.requirementsFor (sampleOS os)) := by
  cases os with
  | linux => exact RTTSample.X86_64.linux_equal
  | windows => exact RTTSample.X86_64.windows_equal
  | macos => exact RTTSample.X86_64.macos_equal

def SampleRun (a : Invocation os) (s : Cpu) (es : SampleLog) (t : Cpu) :=
  LoadedEntry (sampleOS os) (sampleLoad (a.calls (Call.sample.index os.profile))) s ∧
    es = expectedTrace (a.b.child .rtt) s ∧
    Fetched (a.b.child .rtt) s es t

def sampleChildren (a : Invocation os) (rest : Children Cpu) : Children Cpu where
  Log := Sum SampleLog rest.Log
  run k s t := match k with
    | .rtt => sampleRaw a.b s t
    | _ => rest.run k s t
  witness k s t log := match k,log with
    | .rtt,.inl es => SampleRun a s es t
    | .rtt,.inr _ => False
    | _,.inl _ => False
    | _,.inr es => rest.witness k s t es

theorem sampleUniqueReturn {t u : Cpu} {b : Buffers}
    (h : sampleRaw b s t) (k : sampleRaw b s u) : t = u := by
  obtain ⟨_,stopped,path⟩ := h
  obtain ⟨_,done,run⟩ := k
  exact sampleUnique path run stopped done

theorem AtSample.execute (h : AtSample a m slots v w s) (e : Loaded l a) (code : SampleImage a) :
    ∃ t, sampleRaw a.b s t ∧ SampleRun a s (expectedTrace (a.b.child .rtt) s) t ∧
      NormalReturn s t ∧ t.mem = referenceMemory s ∧
      (expectedTrace (a.b.child .rtt) s).length ≤ 56 := by
  have ready := h.entry e code
  have total : RTTSample.X86_64.LoadedContract (sampleOS os) := (sampleEqual os).callingConvention.2.1
  obtain ⟨t,run,mem,abi,_,bound⟩ := total _ s ready
  rw [sampleTarget e] at run bound
  exact ⟨t,⟨_,sampleStops _ _,run⟩,⟨ready,rfl,run⟩,abi,mem,Nat.le_trans bound (by decide)⟩

end Quic.OnAck.X86_64
