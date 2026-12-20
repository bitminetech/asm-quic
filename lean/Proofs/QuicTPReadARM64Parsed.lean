import Proofs.QuicTPReadARM64Decision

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


open EthLib.Networking.Quic (Varint)
variable {q : Pending} {id n : Varint} {key : Nat} {v xs : Wire}


def chooseLog (b : Buffers) : List Event := [⟨b.entry+1184,4,[]⟩,⟨b.entry+1188,4,[]⟩]

theorem chooseLimit (e : Loaded l a) (c : Children Arm64.State)
    (h : CommitAt a s 1184) {x y : Nat} (xb : x < 2^64) (yb : y < 2^64)
    (peer : reg s 9 = BitVec.ofNat 64 x) (old : reg s 10 = BitVec.ofNat 64 y) :
    ∃ t, Route engine os.profile a.b c ((chooseLog a.b).map Observation.step) s t ∧
      CommitAt a t 1192 ∧ t.mem = s.mem ∧ reg t 9 = BitVec.ofNat 64 (max y x) := by
  let u := commitOp8 s
  have p : u.pc = a.b.entry + 1188 := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have first := commitOpStep8 e h.frame h.live h.pc
  have last := commitOpStep9 (s := u) e h.frame h.live p
  have scope : Scoped os.profile a.b (chooseLog a.b) :=
    .cons (e.geometry.observed (d := 1184) (by rw [size os];decide) (by decide) noAccess)
      (.cons (e.geometry.observed (d := 1188) (by rw [size os];decide) (by decide) noAccess) .empty)
  have pc : u.pc + 4 = a.b.entry + 1192 := by rw [p,BitVec.add_assoc];rfl
  refine ⟨commitOp9 u,.block (first.append last) scope,
    ⟨h.frame,h.live,pc,h.sp,h.conn,h.ambient,h.bank⟩,rfl,?_⟩
  change (if ConditionHolds .HI (AddWithCarry64 (reg s 9) (~~~reg s 10) true).2
    then reg s 9 else reg s 10) = _
  rw [cmpHI,peer,old,BitVec.toNat_ofNat,BitVec.toNat_ofNat,Nat.mod_eq_of_lt xb,Nat.mod_eq_of_lt yb]
  simp only [decide_eq_true_eq]
  split
  · rw [Nat.max_eq_right (by omega)]
  · rw [Nat.max_eq_left (by omega)]

end Quic.TPRead.ARM64
