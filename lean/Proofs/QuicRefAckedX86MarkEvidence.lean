import Proofs.QuicRefAckedX86Prior
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {es : List StreamResetAcked.Registered.TraceEvent}

def markKey (a : Invocation os) : Quic.Put24.Contract.Public :=
  let p := buffers a
  let v := flagsPtr p (answer a)
  ⟨childEntry p .reset,v,v,p.childSP os.profile,linkPC p .reset⟩

def markTrace (a : Invocation os) := StreamResetAcked.Registered.trace os.profile (markKey a)

structure MarkEvidence (a : Invocation os) (s t : Cpu) : Prop where
  pc : t.rip = linkPC (buffers a) .reset
  regs : t.regs = {s.regs with rax := 0, rsp := s.regs.rsp + 8}
  live : t.ms = none
  ambient : StreamResetAcked.X86_64.ambient t = StreamResetAcked.X86_64.ambient s
  mem : t.mem = s.mem.writeSize .q (flagsPtr (buffers a) (answer a)) (newFlags a)

theorem MarkRun.evidence (run : MarkRun (d.load .reset) s es t) (e : Loaded l a)
    (h : MarkStart a s) (slot : FlagSlot (buffers a) (answer a)) :
    MarkEvidence a s t ∧ es = markTrace a ∧ es.length ≤ 5 ∧
      StreamResetAcked.Registered.Footprint os.profile (markKey a) := by
  let p := buffers a
  have bound := bound_calls e d
  let m := StreamResetAcked.X86_64.registered (markOS os)
  let f := markLoad (d.load .reset)
  have proof := mark_equal os
  have abi := proof.callingConvention.2 f s es t run.1 run.2
  have mem := (proof.referenceOutput f s es t run.1 run.2).1
  have trace := proof.publicControlAndAddresses.1 f s es t run.1 run.2
  have length := proof.terminationAndBounds.2 f s es t run.1 run.2
  have footprint := proof.memoryBounds f s es t run.1 run.2
  have publicKey : m.publicKey f s = markKey a := by
    have sp : s.regs.rsp = p.childSP os.profile := by rw [child_sp]; exact h.sp
    have ret : f.actualCall + 5 = linkPC p .reset :=
      (mark_link _).trans (continuation_eq bound .reset)
    have dest : f.actualEntry = childEntry p .reset :=
      (mark_entry _).trans (destination bound .reset)
    change Quic.Put24.Contract.Public.mk f.actualEntry s.regs.rdi s.regs.rdi s.regs.rsp
      (f.actualCall + 5) = _
    rw [dest,sp,ret,h.flags];rfl
  have host : (markOS os).profile = os.profile := by cases os <;> rfl
  refine ⟨⟨abi.1.trans ((mark_link _).trans (continuation_eq bound .reset)),abi.2.1,
    abi.2.2.1,abi.2.2.2,?_⟩,?_,?_,?_⟩
  · change t.mem = s.mem.writeSize .q s.regs.rdi
      (StreamResetAcked.mark (s.mem.readSize .q s.regs.rdi)) at mem
    rw [h.flags,h.prior e slot] at mem
    exact mem
  · unfold markTrace
    rw [← publicKey,← host]
    exact trace
  · exact Nat.le_trans (Nat.le_of_eq length)
      (show (StreamResetAcked.Registered.retireSites (markOS os).profile).length ≤ 5 by cases os <;> decide)
  · rw [← publicKey,← host]
    exact footprint

end Quic.RefAcked.X86_64
