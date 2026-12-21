import Proofs.QuicStreamTellX86StreamAdmit
import Proofs.QuicStreamTellNested

namespace Quic.StreamTell.X86_64
open Quic.Baseline
open Quic.Put24.Contract (Load)
open Quic.StreamTell.Registered
open Quic.Handle.Registered (TraceEvent)
open X86

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {s t u : Cpu}


variable {a : Invocation os} {out : Address}

open Quic.StreamFree.Registered (wordAt subvalid submem subinside)
open Quic.HeapAlloc.Registered (offset_in)
open Quic.StreamAdvance.X86_64 (bytes_address)
open Quic.TPWrite.X86_64 (read_word)
open Quic.HeapFree.Registered (inside)

open Quic.StreamFree (word)
open Quic.TPRead.Registered (readsImage)

variable {i : Fin 5} {inner : Load os.profile}

open Quic.StreamAdvance.X86_64 (MemoryFrame)

open Quic.HeapAlloc (Bytes)
variable {m : Bytes} {slots : List (Nat × Address)} {r : Mem}

structure HandleMemory (a : Invocation os) (m : Bytes) (slots : List (Nat × Address)) (r : Mem) : Prop where
  frame : MemoryFrame (Writable os.profile a.b) a.initial.mem r
  bank : Installed os.profile a.b m (bytes r) slots

theorem HandleMemory.save (h : HandleMemory a m slots r) (g : Geometry os.profile a.b)
    (d : Nat) (fit : d+8 ≤ 32) (w : Address) :
    HandleMemory a m slots (r.writeSize .q (handleFrame os.profile a.b + BitVec.ofNat 64 d) w) := by
  obtain ⟨hit,low⟩ := g.handleWord fit
  have can : writes os.profile a.b (handleFrame os.profile a.b + BitVec.ofNat 64 d) 8 :=
    .inr (.inr (.inr hit))
  refine ⟨h.frame.trans (MemoryFrame.word _ _ _ (fun _ hi => g.writeByte can hi)),?_⟩
  exact h.bank.below hit low (Quic.TPWrite.X86_64.store8_bytes _ _ _ (g.writeValid can))

theorem HandleMemory.publish (h : HandleMemory a m slots r) (g : Geometry os.profile a.b)
    (dst : inside a.b.list out 8) (w : Address) :
    HandleMemory a (Quic.StreamFree.Registered.written m out w) slots (r.writeSize .q out w) := by
  have can : writes os.profile a.b out 8 := .inr (.inl dst)
  exact ⟨h.frame.trans (MemoryFrame.word _ _ _ (fun _ hi => g.writeByte can hi)),
    h.bank.writeList g dst (Quic.TPWrite.X86_64.store8_bytes _ _ _ (g.writeValid can))⟩

theorem AtStream.saved (k : AtStream a i s out) (g : Geometry os.profile a.b)
    (bank : Installed os.profile a.b m (bytes s.mem) slots) (base : Address) :
    HandleMemory a m slots (StreamHandle.X86_64.savedMemory s base) := by
  have start : HandleMemory a m slots s.mem := ⟨k.frame,bank⟩
  have save1 := start.save g 8 (by decide) (s.regs.rsi - s.regs.rdi)
  have save2 := save1.save g 16 (by decide) 352
  have save3 := save2.save g 0 (by decide) (base+43)
  have frame : StreamHandle.X86_64.frame s = handleFrame os.profile a.b + 8 := by
    rw [StreamHandle.X86_64.frame,k.sp,handleFrame,BitVec.sub_eq_add_neg,BitVec.sub_eq_add_neg,
      BitVec.add_assoc]
    rfl
  have stack : s.regs.rsp - 32 = handleFrame os.profile a.b := by rw [k.sp];rfl
  simp only [StreamHandle.X86_64.savedMemory,StreamHandle.X86_64.setupStores,
    List.foldl_cons,List.foldl_nil,frame,stack,BitVec.add_assoc]
  simpa only [BitVec.add_zero] using save3

end Quic.StreamTell.X86_64
