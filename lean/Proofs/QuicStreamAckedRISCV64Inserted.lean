import Proofs.QuicStreamAckedRISCV64Admit
import Proofs.QuicStreamAckedGeometry

noncomputable section
namespace Quic.StreamAcked.RISCV64


open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant)
open Quic.Put24.Contract (Load)
open Quic.StreamAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.HeapFree.RISCV64 (patch)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {l : Load .linuxRV} {s t : RAMMachine} {p : Buffers}

open Quic.RangesAdd (readWord Interval)
open Quic.HeapAlloc (Write readLE)

open Quic.CrxTouches.Registered (Obs)
open Quic.RangesAdd (plan)

variable {d : Children l} {b : Bool} {r : Interval} {m : Bytes} {xs : List Interval}
variable {es : List Obs}

structure Inserted (a : Invocation) (b : Bool) (s : RAMMachine) (r : Interval)
    (status : Address) : Prop extends Working a s r where
  pc : Located a s (resumeOffset (addSite b))
  code : HasWord s 10 status
  scratch : Scratch s
  packet : Packed (buffers a) (bytes a s) (input a).incoming 6

theorem Inserting.returned (h : Inserting a b s r) (e : Loaded l a)
    (result : InsertResult insertModel (d.load (addSite b)) (insertCall a s) (buffers a) (input a).stream
      (input a).incoming xs m es t) :
    Inserted a b t r (plan xs ⟨(input a).incoming,6⟩).1.toBitVec := by
  have link := continuation_eq (bound_calls e d) (addSite b)
  have done := result.done
  change t.regs.get? .PC = some (continuation (d.load (addSite b))) at done
  rw [link] at done
  have w : MemoryFrame (buffers a).ram.Contains (bytes a s) (bytes a t) := result.kept
  obtain ⟨present,regs⟩ := insertKept (t := t) (c := insertCall a s) result.toInsertRun
  have f : ProtectedFrame a.footprint s t := result.abi.2
  have same (i : Nat) (v : Address) (keep : ¬ ScratchRegister (xreg i)) (old : HasWord s i v) :
      HasWord t i v := by
    unfold HasWord
    rw [← f.1 _ keep]
    exact old
  refine ⟨⟨⟨same 2 _ (by simp [xreg,ScratchRegister]) h.sp,CallFrame.trans h.fixed f,
    h.saved.stateWrite e.geometry w,h.writes.trans (w.weaken fun _ => Or.inl)⟩,
    same 9 _ (by simp [xreg,ScratchRegister]) h.state,
    same 8 _ (by simp [xreg,ScratchRegister]) h.ptr,
    same 19 _ (by simp [xreg,ScratchRegister]) h.start,
    same 20 _ (by simp [xreg,ScratchRegister]) h.stop⟩,done,?_,
    fun i hi => regs i (h.scratch i hi),h.packet.stateWrite e.geometry w⟩
  change t.regs.get? .x10 = some (plan xs ⟨(input a).incoming,6⟩).1.toBitVec
  rw [← result.status]
  exact mapReg t .x10 present

theorem Inserting.perform (h : Inserting a b s r) (e : Loaded l a) (env : InsertEnv a d)
    (q : Prepared a s m xs) :
    ∃ es t, InsertRun insertModel (d.load (addSite b)) (insertCall a s) es t ∧
      InsertTrace insertModel (addLayout (buffers a) (input a).stream (d.load (addSite b)))
        (input a).incoming xs es ∧
      Inserted a b t r (plan xs ⟨(input a).incoming,6⟩).1.toBitVec ∧
      View (buffers a) (arena a t) (add m (input a).stream (input a).incoming) := by
  obtain ⟨es,t,out⟩ := Handoff.invoke (f := insertModel) (l := d.load (addSite b)) (p := buffers a)
    (s := (input a).stream) (m := m) (r := (input a).incoming) (xs := xs)
    insertEqual (c := (insertCall a s)) q
    (h.layout (d.load (addSite b))) (h.entered e env q)
  exact ⟨es,t,out.toInsertRun,out.trace,h.returned (d := d) (m := m) (xs := xs) e out,out.updated⟩

end Quic.StreamAcked.RISCV64
