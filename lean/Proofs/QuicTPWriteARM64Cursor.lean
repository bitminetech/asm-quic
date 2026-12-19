import Proofs.QuicTPWriteARM64Integer

namespace Quic.TPWrite.ARM64

open Arm64
open Quic.Baseline Quic.TPWrite.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000

open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {key v : EthLib.Networking.Quic.Varint}

variable {off : Nat}

open EthLib.Networking.Quic (Varint)

variable {m : Bytes} {xs : List UInt8} {i j : Nat} {x : Input}

structure Carry (a : Invocation os) (t : State) : Prop where
  config : reg t 20 = a.b.config
  connection : reg t 19 = a.b.connection
  answer : reg t 21 = a.b.answer
  vector : t.vregs = a.initial.vregs
  kept : ∀ j : BitVec 5, (j = 18 ∨ 25 ≤ j.toNat ∧ j.toNat < 29) →
    t.regs.read j = a.initial.regs.read j

theorem Carry.next (h : Carry a s)
    (vector : t.vregs = s.vregs)
    (keep : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 30 → t.regs.read j = s.regs.read j) :
    Carry a t := by
  refine ⟨(keep 20 (by decide) (by decide)).trans h.config,
    (keep 19 (by decide) (by decide)).trans h.connection,
    (keep 21 (by decide) (by decide)).trans h.answer,vector.trans h.vector,?_⟩
  intro j hj
  exact (keep j (by bv_omega) (by bv_omega)).trans (h.kept j hj)

structure Cursor {os : OS} (a : Invocation os) (m : Bytes) (xs : List UInt8) (i : Nat) (t : State) : Prop where
  pc : At a t i
  data : Appended os.profile a.b m (bytes t.mem) 0 xs
  carry : Carry a t
  dst : reg t 0 = dest a.b xs.length
  sp : t.sp = a.b.fp os.profile

theorem Cursor.run (h : Cursor a m xs (putBegin k) s)
    (e : Loaded l a) (z : Environment a)
    (id : reg s 1 = BitVec.ofNat 64 key.val) (val : reg s 2 = BitVec.ofNat 64 v.val)
    (fit : xs.length + (TPInt.encode key v).length ≤ 88) :
    ∃ t es, Route engine os.profile a.b (children a) es s t ∧ IntegerTrace a k key v xs.length es ∧
      Cursor a m (xs ++ TPInt.encode key v) (moveBase (integerIndex k) + 20) t := by
  obtain ⟨t,es,run,r,c⟩ := integer (key := key) (v := v) e z h.pc h.sp id val h.dst
    h.data.room fit
  have data := c.data
  rw [← Nat.zero_add xs.length] at data
  refine ⟨t,es,run,r,c.pc,h.data.append data,h.carry.next c.vector c.kept,?_,c.sp⟩
  rw [List.length_append]
  exact c.dst

end Quic.TPWrite.ARM64
