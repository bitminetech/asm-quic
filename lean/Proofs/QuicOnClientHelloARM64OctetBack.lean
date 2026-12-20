import Proofs.QuicOnClientHelloARM64OctetArrival

namespace Quic.OnClientHello.ARM64.Octet
open Quic.Baseline Quic.OnClientHello.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.HeapFree.Registered (inside)
open Quic.StreamFree.Registered (wordAt subvalid)
open Quic.TPWrite.ARM64 (read_word)
variable {s : Arm64.State}

variable {origin : Arm64.State} {cur : Address} {hi : UInt8} {k : ByteField} {n : Nat}

structure Back (a : Invocation os) (k : ByteField) (origin t : Arm64.State) (cur : Address) (n : Nat) : Prop where
  pc : t.pc = resume k a.b
  frame : Framed a t
  live : t.status = .Running
  sp : t.sp = a.b.fp os.profile
  status : reg t 0 = 0
  kept : ∀ i : BitVec 5, i ≠ 0 → i ≠ 1 → i ≠ 2 → i ≠ 3 → i ≠ 9 → i ≠ 30 →
    t.regs.read i = origin.regs.read i
  ambient : t.vregs = origin.vregs
  reply : ByteReply os.profile a.b (bytes origin.mem) (bytes t.mem) cur n

theorem Arrived.execute (h : Arrived a k origin s cur hi)
    (e : Loaded l a) (z : DecoderImage a) (rest : Children Arm64.State)
    (value : Rd8.reference 1 hi = some n) :
    ∃ t, Route engine os.profile a.b (Quic.OnClientHello.ARM64.decodedChildren a (decodedChildren a rest))
      [.nested .rd8 (.inr (.inl (wordLog os.profile a.b)))] s t ∧ Back a k origin t cur n := by
  have cert := certifyByte e z k h.frame h.pc h.live h.sp h.arg h.cap h.out h.len h.returning
  obtain ⟨t,route,done,ret,mem⟩ := executeByte e rest k cert h.arg h.cap h.out h.len h.returning
  have data (v : Address) (u : UInt8) (eq : bytes s.mem v.toNat = u) :
      s.mem.read8 v = u.toBitVec := by
    rw [← eq,show bytes s.mem v.toNat = UInt8.ofBitVec (s.mem.read8 v) from
      Quic.StreamAdvance.ARM64.bytes_address _ _]
  have store : t.mem = s.mem.write64 (slot os.profile a.b 16) (BitVec.ofNat 64 n) := by
    rw [mem,Quic.Rd8.ARM64.referenceMemory,h.arg,h.out]
    exact byteResult h.len (data _ _ h.args.first) value _ _
  obtain ⟨f,edited⟩ := store_at e h.frame (t := t) (e.geometry.slotWord (i := 16) (by omega)) store
  have vec : t.vregs = s.vregs := by
    have eq := congrArg Arm64.State.vregs ret.2.2.2.2.2
    exact eq
  refine ⟨t,route,done,f,ret.2.2.1,ret.2.1.trans h.sp,?_,?_,vec.trans h.ambient,h.args.reply e.geometry edited⟩
  · change Rd8.ARM64.input t = _
    rw [ret.2.2.2.1,h.len];rfl
  · intro i a0 a1 a2 a3 a9 a30
    exact (ret.2.2.2.2.1 i a0 a3).trans (h.kept i a0 a1 a2 a9 a30)

end Quic.OnClientHello.ARM64.Octet
