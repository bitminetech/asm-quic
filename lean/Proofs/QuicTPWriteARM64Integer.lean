import Proofs.QuicTPWriteAppend
import Proofs.QuicTPWriteARM64SendScope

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

structure Advanced {os : OS} (a : Invocation os) (k : Fin 6) (key v : Varint) (off : Nat) (s t : State) : Prop where
  pc : At a t (moveBase (integerIndex k) + 20)
  data : Appended os.profile a.b (bytes s.mem) (bytes t.mem) off (TPInt.encode key v)
  dst : reg t 0 = dest a.b (off+(TPInt.encode key v).length)
  sp : t.sp = a.b.fp os.profile
  vector : t.vregs = s.vregs
  kept : ∀ j : BitVec 5, 18 ≤ j.toNat → j.toNat < 30 → t.regs.read j = s.regs.read j

theorem integer (e : Loaded l a) (z : Environment a) (p : At a s (putBegin k))
    (sp : s.sp = a.b.fp os.profile)
    (id : reg s 1 = BitVec.ofNat 64 key.val) (val : reg s 2 = BitVec.ofNat 64 v.val)
    (cursor : reg s 0 = dest a.b off)
    (room : wordAt (bytes s.mem) (field os.profile a.b 16) = 17)
    (fit : off + (TPInt.encode key v).length ≤ 88) :
    ∃ t es, Route engine os.profile a.b (children a) es s t ∧ IntegerTrace a k key v off es ∧
      Advanced a k key v off s t := by
  obtain ⟨u,path,h⟩ := send (key := key) (v := v) e p sp id val cursor room
  obtain ⟨w,t,es,route,trace,back,c,out⟩ := h.ready.fieldRun e z h.memory.dest fit
  have run := Route.append (Route.block path (sendScope e k)) route
  refine ⟨t,_,run,⟨es,trace,rfl⟩,c.pc,h.memory.appended e.geometry back.result c.data out,
    c.dst,c.sp,c.vector.trans (back.vectors.trans h.vector),?_⟩
  intro j hj lt
  refine (c.kept j hj lt).trans (Eq.trans ?_ (h.kept j hj lt))
  have pres := back.kept j hj (by omega)
  simp [State.readReg64] at pres
  split at pres
  · bv_omega
  · exact pres

end Quic.TPWrite.ARM64
