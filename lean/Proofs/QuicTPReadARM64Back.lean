import Proofs.QuicTPReadARM64Execute
import Proofs.QuicTPReadReply

namespace Quic.TPRead.ARM64
open Quic.Baseline Quic.TPRead.Registered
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

open Quic.Vget (relativeAddress)
open Arm64
variable {t : Arm64.State}
variable {m : Bytes} {cur last : Address} {wire : Wire} {i : Nat}

variable {origin : Arm64.State} {k : ReadKind}

structure Back (a : Invocation os) (k : ReadKind) (origin t : Arm64.State)
    (cur last : Address) (wire : Wire) : Prop where
  pc : t.pc = resume k a.b
  frame : Framed a t
  live : t.status = .Running
  sp : t.sp = a.b.fp os.profile
  status : reg t 0 = decodedStatus wire
  kept : ∀ j : BitVec 5, 18 ≤ j.toNat → j ≠ 30 → j ≠ 31 → t.regs.read j = origin.regs.read j
  ambient : t.vregs = origin.vregs
  reply : Reply os.profile a.b (bytes origin.mem) (bytes t.mem) cur last wire

theorem writeReply (e : Loaded l a) (f : Framed a s)
    (mem : t.mem = decodedMemory wire s.mem (fun w v =>
      (s.mem.write64 (arg os.profile a.b 16) w).write64 (arg os.profile a.b 24) v)) :
    Framed a t ∧ bytes t.mem = replyBytes os.profile a.b (bytes s.mem) wire := by
  unfold replyBytes decodedMemory at *
  cases eq : (EthLib.Networking.Quic.Varint.decodeList wire).toOption <;> rw [eq] at mem
  · change t.mem = s.mem at mem
    unfold Framed
    rw [mem]
    exact ⟨f,rfl⟩
  · rename_i pair
    obtain ⟨n,ys⟩ := pair
    let w := BitVec.ofNat 64 (Quic.TPRead.width wire)
    let v := BitVec.ofNat 64 n.val
    let mid := {s with mem := s.mem.write64 (arg os.profile a.b 16) w}
    obtain ⟨f1,first⟩ := store_at (t := mid) (w := w) e f (e.geometry.argWrite (i := 16) (by decide)) rfl
    obtain ⟨f2,second⟩ := store_at (t := t) (w := v) e f1 (e.geometry.argWrite (i := 24) (by decide)) mem
    refine ⟨f2,?_⟩
    rw [second,first]

theorem Arrived.back (h : Arrived a k origin s cur last wire) (e : Loaded l a)
    (ret : Quic.Vget.ARM64.NormalReturn s t)
    (memory : t.mem = Quic.Vget.ARM64.referenceMemory s) :
    Back a k origin t cur last wire := by
  obtain ⟨status,mem⟩ := h.result ret memory
  obtain ⟨f,reply⟩ := writeReply (wire := wire) e h.frame mem
  have sp : t.sp = s.sp := by
    have eq := congrArg Arm64.State.sp ret.2.2.1
    exact eq
  have vec : t.vregs = s.vregs := by
    have eq := congrArg Arm64.State.vregs ret.2.2.1
    exact eq
  refine ⟨ret.1.trans h.returning,f,ret.2.1,sp.trans h.sp,status,?_,vec.trans h.ambient,h.args.reply e.geometry reply⟩
  intro j hj ne nz
  rw [← h.kept j hj ne]
  have eq := ret.2.2.2.2 j (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega) (by bv_omega)
  simp [Arm64.State.readReg64,Arm64.State.readReg] at eq
  split at eq
  · exact (nz (by assumption)).elim
  · exact eq

end Quic.TPRead.ARM64
