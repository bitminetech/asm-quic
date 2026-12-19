import Proofs.QuicTPReadARM64TokenSites
import Proofs.QuicTPReadToken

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

theorem MarkedAt.tokenError (h : MarkedAt a s 1204 cur wire q 2)
    (fresh : 2 ∉ q.seen) : AtError a s :=
  ⟨cur,wire,tokenState q (tokenValue os.profile a.b (bytes s.mem)),
    h.frame,h.live,h.pc,h.sp,h.conn,h.cursor,h.stop,h.seen,h.ambient,
    h.mem.tokenSnapshot fresh⟩

def tokenSizeLog (b : Buffers) : List Event :=
  [⟨b.entry+856,4,[]⟩,
   ⟨b.entry+860,4,[]⟩]

theorem tokenSizeScope (e : Loaded l a) : Scoped os.profile a.b (tokenSizeLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 856)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 860)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem tokenSizeCheck (e : Loaded l a) (c : Children Arm64.State)
    (h : MarkedAt a s 856 cur wire q 2) (args : Payload a s cur id n) :
    ∃ t, Route engine os.profile a.b c ((tokenSizeLog a.b).map Observation.step) s t ∧
      MarkedAt a t (if n.val ≠ 16 then 1204 else 864) cur wire q 2 ∧
      reg t 26 = cur + BitVec.ofNat 64 n.val := by
  have p0 := h.pc
  have r0 := tokenOpStep0 e h.frame h.live p0
  let u1 := tokenOp0 s
  have p1 : u1.pc = a.b.entry + 860 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := tokenOpStep1 (s := u1) e h.frame h.live p1
  have path : Path engine os.profile a.b (tokenSizeLog a.b) s (tokenOp1 u1) := by
    have steps := r0.append r1
    exact steps
  have flag : ConditionHolds .NE u1.pstate = decide (n.val ≠ 16) := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 25) (~~~16#64) true).2 = _
    rw [cmpNE,args.len]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq];exact tokenLength n)
  have run := Route.block (c := c) path (tokenSizeScope e)
  unfold tokenOp1 at run
  rw [flag] at run
  by_cases reject : n.val ≠ 16
  · simp only [decide_eq_true_eq,if_pos reject] at run ⊢
    have target : u1.pc + 344 = a.b.entry + 1204 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,args.finish⟩
  · simp only [decide_eq_true_eq,if_neg reject] at run ⊢
    have target : u1.pc + 4 = a.b.entry + 864 := by
      rw [p1];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,args.finish⟩

end Quic.TPRead.ARM64
