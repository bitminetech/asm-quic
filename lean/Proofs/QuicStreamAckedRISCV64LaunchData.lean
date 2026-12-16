import Proofs.QuicStreamAckedRISCV64Launch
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

variable {d : Children l} {b : Bool} {r : Interval} {m : Bytes} {xs : List Interval}

def Prepared (a : Invocation) (s : RAMMachine) (m : Bytes) (xs : List Interval) :=
  Handoff .linuxRV (buffers a) (input a).stream (bytes a s) m (input a).incoming xs

theorem Inserting.layout (h : Inserting a b s r) (l : Load .linuxRV) :
    insertModel.layout l (insertCall a s) = addLayout (buffers a) (input a).stream l := by
  change RangesAdd.RISCV64.layout l (insertCall a s) = _
  have sp : s.regs.get? .x2 = some (frame (buffers a)) := h.sp
  have adj : (buffers a).childSP .linuxRV = frame (buffers a) := BitVec.sub_zero _
  simp only [RangesAdd.RISCV64.layout,insertCall,sp,addLayout,adj]
  rfl

theorem Inserting.prepared (h : Inserting a b s r) (e : Loaded l a)
    (v : View (buffers a) (arena a s) m)
    (eq : StreamAdvance.pending (input a).stream m = xs)
    (wf : RangesAdd.wellFormed xs) (size : xs.length ≤ 6) : Prepared a s m xs := by
  refine ⟨e.geometry,slot_fit a,a.input.queue.slot.aligned,h.packet.request e.geometry,
    v,eq,wf,size,?_⟩
  have fit : (input a).start.toNat + (input a).length.toNat < 2^64 := a.input.valid.1
  change (input a).start.toNat ≤ ((input a).start + (input a).length).toNat
  rw [BitVec.toNat_add,Nat.mod_eq_of_lt fit]
  omega

theorem Inserting.linked (h : Inserting a b s r) (e : Loaded l a) (d : Children l)
    (q : Prepared a s m xs) :
    RangesAdd.Registered.Linked .linuxRV (d.load (addSite b)) (bytes a s)
      (insertModel.layout (d.load (addSite b)) (insertCall a s)) := by
  rw [h.layout]
  exact (bound_calls e d).linked b q (wrapper_bytes e h.writes)

theorem Inserting.loans (h : Inserting a b s r) (e : Loaded l a) (env : InsertEnv a d)
    (q : Prepared a s m xs) :
    RangesAdd.Registered.Loans .linuxRV insertModel.image (bytes a s)
      (insertModel.layout (d.load (addSite b)) (insertCall a s)) := by
  rw [h.layout]
  exact Handoff.loans q _ _ e.stackAligned
    (env.valid b) (env.state b) (env.separate b _ ((bound_calls e d).within _))

theorem Inserting.read (h : Inserting a b s r) (e : Loaded l a)
    (ok : RangesAdd.RISCV64.stable (insertCall a s) t)
    {v : Address} {w : Nat} (rd : canRead (buffers a) v w) :
    RangesAdd.RISCV64.readGrant (insertCall a s) t v w := by
  have st := CallFrame.trans h.fixed ok
  obtain ⟨tr,mem,eff,_⟩ := e.loads t st v w rd
  obtain ⟨status,mode,get,pv,tl⟩ := e.translation t st
  exact ⟨⟨a.physical v,tr,mem⟩,eff,rd.2.1,status,mode,get,pv,(e.live t st).1,tl⟩

end Quic.StreamAcked.RISCV64
