import Proofs.QuicStreamTellARM64StreamAdmit
import Proofs.QuicStreamTellNested

namespace Quic.StreamTell.ARM64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.Handle.Registered (TraceEvent)
open Arm64

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {s t u : Arm64.State}


variable {a : Invocation os} {out : Address}

open Quic.StreamFree.Registered (wordAt subvalid submem subinside)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamAdvance.ARM64 (bytes_address MemoryFrame)
open Quic.TPWrite.ARM64 (read_word)
open Quic.HeapFree.Registered (inside)

open Quic.StreamFree (word)
open Quic.TPRead.Registered (readsImage)

variable {i : Fin 5} {inner : Load os.profile}

open Quic.StreamAdvance.ARM64 (MemoryFrame)

open Quic.HeapAlloc (Bytes)
variable {m : Bytes} {slots : List (Nat × Address)} {r : Memory}

structure HandleMemory (a : Invocation os) (m : Bytes) (slots : List (Nat × Address)) (r : Memory) : Prop where
  frame : MemoryFrame (Writable os.profile a.b) a.initial.mem r
  bank : Installed os.profile a.b m (bytes r) slots

theorem HandleMemory.save (h : HandleMemory a m slots r) (g : Geometry os.profile a.b)
    (d : Nat) (fit : d+8 ≤ 32) (w : Address) :
    HandleMemory a m slots (r.write64 (handleFrame os.profile a.b + BitVec.ofNat 64 d) w) := by
  obtain ⟨hit,low⟩ := g.handleWord fit
  have can : writes os.profile a.b (handleFrame os.profile a.b + BitVec.ofNat 64 d) 8 :=
    .inr (.inr (.inr hit))
  refine ⟨h.frame.trans (MemoryFrame.word _ _ _ (fun _ hi => g.writeByte can hi)),?_⟩
  exact h.bank.below hit low (Quic.TPWrite.ARM64.store8_bytes _ _ _ (g.writeValid can))

theorem HandleMemory.publish (h : HandleMemory a m slots r) (g : Geometry os.profile a.b)
    (dst : inside a.b.list out 8) (w : Address) :
    HandleMemory a (Quic.StreamFree.Registered.written m out w) slots (r.write64 out w) := by
  have can : writes os.profile a.b out 8 := .inr (.inl dst)
  exact ⟨h.frame.trans (MemoryFrame.word _ _ _ (fun _ hi => g.writeByte can hi)),
    h.bank.writeList g dst (Quic.TPWrite.ARM64.store8_bytes _ _ _ (g.writeValid can))⟩

theorem AtStream.saved (k : AtStream a i s out) (g : Geometry os.profile a.b)
    (bank : Installed os.profile a.b m (bytes s.mem) slots) :
    HandleMemory a m slots (StreamHandle.ARM64.savedMemory s) := by
  have start : HandleMemory a m slots s.mem := ⟨k.frame,bank⟩
  have save1 := start.save g 0 (by decide) (StreamHandle.ARM64.argument s 29)
  have save2 := save1.save g 8 (by decide) (StreamHandle.ARM64.argument s 30)
  have save3 := save2.save g 16 (by decide) (StreamHandle.ARM64.argument s 1 - StreamHandle.ARM64.argument s 0)
  have save4 := save3.save g 24 (by decide) 352
  have frame : StreamHandle.ARM64.frame s = handleFrame os.profile a.b := by
    rw [StreamHandle.ARM64.frame,k.sp];rfl
  simp only [StreamHandle.ARM64.savedMemory,StreamHandle.ARM64.saves,
    List.foldl_cons,List.foldl_nil,frame]
  simpa only [BitVec.add_zero] using save4

end Quic.StreamTell.ARM64
