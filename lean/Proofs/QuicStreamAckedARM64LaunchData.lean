import Proofs.QuicStreamAckedARM64Launch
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

variable {d : Children l} {b : Bool} {r : Interval} {m : Bytes} {xs : List Interval}

def Prepared (a : Invocation os) (s : State) (m : Bytes) (xs : List Interval) :=
  Handoff os.profile (buffers a) (input a).stream (bytes s.mem) m (input a).incoming xs

theorem Inserting.layout (h : Inserting a b s r) (l : Load os.profile) :
    (insertModel os).layout l s = addLayout (buffers a) (input a).stream l := by
  change RangesAdd.ARM64.layout l s = _
  unfold RangesAdd.ARM64.layout addLayout continuation
  rw [show RangesAdd.ARM64.reg s 0 = _ from h.listArg,show RangesAdd.ARM64.reg s 1 = _ from h.reqArg,
    h.sp,child_sp,show os.profile.callLength = 4 by cases os <;> rfl]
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

theorem Inserting.linked (h : Inserting a b s r) (e : Loaded l a) (env : InsertEnv a d)
    (q : Prepared a s m xs) :
    RangesAdd.Registered.Linked os.profile (d.load (addSite b)) (bytes s.mem)
      ((insertModel os).layout (d.load (addSite b)) s) := by
  rw [h.layout]
  exact (bound_calls e d).linked b q (wrapper_bytes e env h.writes)

theorem Inserting.loans (h : Inserting a b s r) (e : Loaded l a) (env : InsertEnv a d)
    (q : Prepared a s m xs) :
    RangesAdd.Registered.Loans os.profile (insertModel os).image (bytes s.mem)
      ((insertModel os).layout (d.load (addSite b)) s) := by
  rw [h.layout]
  exact Handoff.loans q _ _ (by cases os <;> exact e.stackAligned)
    (env.valid b) (env.state b) (env.separate b _ ((bound_calls e d).within _))

theorem InsertEnv.protected (env : InsertEnv a d) (b : Bool) {v : Address}
    (pos : (insertCode (d.load (addSite b))).Contains v) :
    ¬ mutable os.profile (buffers a) v := by
  rintro (st|sp)
  · exact env.state b v st pos
  · exact env.stack b v (stack_in sp) pos

theorem Inserting.image (h : Inserting a b s r) (env : InsertEnv a d) :
    RangesAdd.ARM64.HasImage (d.load (addSite b)).actualEntry s.mem := by
  intro i
  obtain ⟨aligned,executable,fetched⟩ := env.child b i
  refine ⟨aligned,(h.writes.executable _ _).trans executable,?_⟩
  rw [← fetched,h.writes.read32]
  intro j hj
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]
  apply env.protected b
  apply address_inside _ (env.valid b)
  have lim := i.isLt
  have width : RangesAdd.ARM64.image.length = 4 * RangesAdd.ARM64.words.length := by decide +kernel
  change _ < RangesAdd.ARM64.image.length
  rw [width]
  omega

end Quic.StreamAcked.ARM64
