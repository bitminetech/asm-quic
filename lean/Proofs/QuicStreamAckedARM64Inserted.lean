import Proofs.QuicStreamAckedARM64Admit
import Proofs.QuicStreamAckedGeometry

namespace Quic.StreamAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.CrxTouches.Registered (Obs)
open Quic.RangesAdd (plan)

variable {d : Children l} {b : Bool} {r : Interval} {m : Bytes} {xs : List Interval}
variable {es : List Obs}

structure Inserted (a : Invocation os) (b : Bool) (s : State) (r : Interval)
    (status : Address) : Prop extends Working a s r where
  pc : Located a s (resumeOffset (addSite b))
  code : reg s 0 = status
  packet : Packed (buffers a) s.mem (input a).incoming 6

theorem Inserting.returned (h : Inserting a b s r) (e : Loaded l a)
    (result : InsertResult (insertModel os) (d.load (addSite b)) s (buffers a) (input a).stream
      (input a).incoming xs m es t) :
    Inserted a b t r (plan xs ⟨(input a).incoming,6⟩).1.toBitVec := by
  have link := continuation_eq (bound_calls e d) (addSite b)
  have done := result.done
  change t.pc = ((insertModel os).layout (d.load (addSite b)) s).continuation at done
  rw [h.layout] at done
  change t.pc = continuation (d.load (addSite b)) at done
  rw [link] at done
  have keep := insertKept result.toInsertRun
  have w : MemoryFrame (buffers a).ram.Contains s.mem t.mem := by
    refine ⟨?_,keep.memory.perm,keep.memory.readable⟩
    intro v hv
    have same : bytes t.mem v.toNat = bytes s.mem v.toNat := result.kept v hv
    rw [bytes_address,bytes_address] at same
    exact congrArg UInt8.toBitVec same
  have abi := result.abi.2.2.2
  have fixed : Fixed a t := by
    refine ⟨keep.vectors.trans h.fixed.1,?_⟩
    intro j hi n19 n20 n21 n22 n23 n24 n29 n30
    rw [← h.fixed.2 j hi n19 n20 n21 n22 n23 n24 n29 n30]
    by_cases top : j = 31#5
    · subst j; exact keep.raw
    have eq := abi j (by omega)
    simpa only [RangesAdd.ARM64.reg,State.readReg64,beq_iff_eq,top,if_false] using eq
  exact ⟨⟨⟨result.abi.2.2.1,result.abi.2.1.trans h.sp,fixed,
    h.saved.stateWrite e.geometry w,h.writes.trans (w.weaken fun _ => Or.inl)⟩,
    (abi 19 (by decide)).trans h.state,(abi 20 (by decide)).trans h.ptr,
    (abi 21 (by decide)).trans h.start,(abi 22 (by decide)).trans h.stop⟩,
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

end Quic.StreamAcked.ARM64
