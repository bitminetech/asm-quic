import Proofs.QuicRefAckedARM64Return
import Proofs.QuicRefAckedGeometry

namespace Quic.RefAcked.ARM64


open Arm64
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)
open Quic.RefAcked.Registered

open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.ARM64 (MemoryFrame spAligned_of_mod address_inside)
set_option maxRecDepth 30000
set_option maxHeartbeats 4200000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : State} {p : Buffers}


structure Boot (a : Invocation os) (s : State) : Prop where
  pc : s.pc = (buffers a).entry + 20
  running : s.status = .Running
  sp : s.sp = frame (buffers a)
  state : reg s 0 = (buffers a).state
  arg : reg s 1 = (buffers a).request
  fixed : Fixed a s
  spills : Spills (buffers a) a.initial s.mem
  writes : MemoryFrame ((buffers a).stackWrite os.profile).Contains a.initial.mem s.mem

theorem boot (e : Loaded l a) :
    ∃ s, Steps (buffers a).entry (firstTrace (buffers a)) a.initial s ∧ Boot a s := by
  obtain ⟨spills,writes⟩ := saved e.geometry a.initial a.initial.mem
  obtain ⟨path,pc,sp,running,mem⟩ := first_run e
  rw [← mem] at spills writes
  refine ⟨_,path,pc,running,sp,rfl,rfl,?_,spills,writes⟩
  refine ⟨rfl,?_⟩
  intro j _ _ _ _ _ _ _ ne _
  change (a.initial.regs.write 29 (frame (buffers a))).read j = _
  simp [RegFile.read,RegFile.write,ne]

def frameRef (a : Invocation os) := (buffers a).state + input a

def tag (a : Invocation os) := arena a a.initial (input a).toNat

theorem ref_fit (a : Invocation os) : (input a).toNat + 16 ≤ (buffers a).extent :=
  a.input.ref_fit

theorem ref_nat (e : Loaded l a) : (frameRef a).toNat = (buffers a).state.toNat + (input a).toNat := by
  have h := e.geometry.stateValid
  change (buffers a).state.toNat + (buffers a).extent ≤ 2^64 at h
  have f := ref_fit a
  unfold frameRef
  rw [BitVec.toNat_add,Nat.mod_eq_of_lt (by omega)]

theorem ref_scope (e : Loaded l a) (d n : Nat) (fit : d+n ≤ 16) (pos : 0 < n) :
    inside (buffers a).ram (frameRef a + BitVec.ofNat 64 d) n := by
  have f := ref_fit a
  have v := e.geometry.stateValid
  have shift : frameRef a + BitVec.ofNat 64 d = (buffers a).state + BitVec.ofNat 64 ((input a).toNat + d) := by
    simp [frameRef,BitVec.ofNat_add,BitVec.add_assoc]
  rw [shift]
  all_goals
    exact inside_offset v (by change (input a).toNat + d + n ≤ (buffers a).extent; omega) pos

end Quic.RefAcked.ARM64
