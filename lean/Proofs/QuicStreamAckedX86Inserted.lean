import Proofs.QuicStreamAckedX86Admit
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.CrxTouches.Registered (Obs)
open Quic.RangesAdd (plan)

variable {d : Children l} {b : Bool} {r : Interval} {m : Bytes} {xs : List Interval}
variable {es : List Obs}

structure Inserted (a : Invocation os) (b : Bool) (s : Cpu) (r : Interval)
    (status : Address) : Prop extends Working a s r where
  pc : Located a s (resumeOffset (addSite b))
  code : s.regs.rax = status
  packet : Packed (buffers a) s.mem (input a).incoming 6

theorem Inserting.returned (h : Inserting a b s r) (e : Loaded l a)
    (result : InsertResult (insertModel os) (d.load (addSite b)) s (buffers a) (input a).stream
      (input a).incoming xs m es t) :
    Inserted a b t r (plan xs ⟨(input a).incoming,6⟩).1.toBitVec := by
  have link := continuation_eq (bound_calls e d) (addSite b)
  have done := result.done
  change t.rip = ((insertModel os).layout (d.load (addSite b)) s).continuation at done
  rw [h.layout] at done
  change t.rip = continuation (d.load (addSite b)) at done
  rw [link] at done
  have keep := insertKept result.toInsertRun
  have w : MemoryFrame (buffers a).ram.Contains s.mem t.mem := by
    intro v hv
    have same : bytes t.mem v.toNat = bytes s.mem v.toNat := result.kept v hv
    rw [bytes_address,bytes_address] at same
    exact congrArg UInt8.toBitVec same
  have abi := result.abi.2.2.2
  have sp : t.regs.rsp = frame (buffers a) := by
    have eq : t.regs.rsp = s.regs.rsp + 8 := result.abi.2.1
    rw [eq,h.sp]; bv_omega
  have fixed : Fixed a t :=
    ⟨keep.trans h.fixed.1,(abi .r14 (by simp [RangesAdd.X86_64.preserved])).trans h.fixed.2.1,
      (abi .r15 (by simp [RangesAdd.X86_64.preserved])).trans h.fixed.2.2⟩
  exact ⟨⟨⟨result.abi.2.2.1,sp,fixed,h.saved.stateWrite e.geometry w,
    h.writes.trans (w.weaken fun _ => Or.inl)⟩,
    (abi .rbp (by simp [RangesAdd.X86_64.preserved])).trans h.ptr,
    (abi .r12 (by simp [RangesAdd.X86_64.preserved])).trans h.start,
    (abi .r13 (by simp [RangesAdd.X86_64.preserved])).trans h.stop,
    (abi .rbx (by simp [RangesAdd.X86_64.preserved])).trans h.list⟩,
    done,result.status,h.packet.stateWrite e.geometry w⟩

theorem Inserting.perform (h : Inserting a b s r) (e : Loaded l a) (env : InsertEnv a d)
    (q : Prepared a s m xs) :
    ∃ es t, InsertRun (insertModel os) (d.load (addSite b)) s es t ∧
      InsertTrace (insertModel os) (addLayout (buffers a) (input a).stream (d.load (addSite b)))
        (input a).incoming xs es ∧
      Inserted a b t r (plan xs ⟨(input a).incoming,6⟩).1.toBitVec ∧
      View (buffers a) (arena a t) (add m (input a).stream (input a).incoming) := by
  obtain ⟨es,t,out⟩ := Handoff.invoke (f := (insertModel os)) (l := d.load (addSite b)) (p := buffers a)
    (s := (input a).stream) (m := m) (r := (input a).incoming) (xs := xs)
    (insertEqual os) (c := s) q
    (h.layout (d.load (addSite b))) (h.entered e env q)
  exact ⟨es,t,out.toInsertRun,out.trace,h.returned (d := d) (m := m) (xs := xs) e out,out.updated⟩

end Quic.StreamAcked.X86_64
