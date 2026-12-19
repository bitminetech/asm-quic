import Proofs.QuicTPReadARM64RetrySites
import Proofs.QuicTPReadRetryFlag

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

open Quic.HeapAlloc (readLE)

def retryFlagLog (b : Buffers) : List Event :=
  [⟨b.entry+976,4,[(.read,b.connection+72,8)]⟩,
   ⟨b.entry+980,4,[]⟩,
   ⟨b.entry+984,4,[]⟩]

theorem retryFlagScope (e : Loaded l a) : Scoped os.profile a.b (retryFlagLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 976)
    (by rw [size os];decide) (by decide) (singleAccess
      (x := (.read,a.b.connection+72,8))
      (show reads os.profile a.b (a.b.connection+72) 8 from
        .inl (g.connectionRead (d := 72) (by decide))))) ?_
  refine Scoped.cons (g.observed (d := 980)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 984)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem retryFlagCheck (e : Loaded l a) (c : Children Arm64.State)
    (h : MarkedAt a s 976 cur wire q key)
    (args : Payload a s cur id n) :
    ∃ t, Route engine os.profile a.b c ((retryFlagLog a.b).map Observation.step) s t ∧
      MarkedAt a t (if (context (view (bytes a.initial.mem) a.b.connection)).retried = false then 1204 else 988) cur wire q key ∧
      Payload a t cur id n := by
  have p0 := h.pc
  have r0 := retryOpStep0 e h.frame h.live h.pc
    (by rw [h.conn];exact Framed.read e h.frame _ _ (.inl (e.geometry.connectionRead (d := 72) (by decide))))
  let u := retryOp0 s
  have pc : u.pc = a.b.entry + 980 := by
    change s.pc + 4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := retryOpStep1 (s := u) e h.frame h.live pc
  let w := retryOp1 u
  have pc' : w.pc = a.b.entry + 984 := by
    change u.pc + 4 = _
    rw [pc,BitVec.add_assoc];rfl
  have r2 := retryOpStep2 (s := w) e h.frame h.live pc'
  have path : Path engine os.profile a.b (retryFlagLog a.b) s (retryOp2 w) := by
    have steps := (r0.append r1).append r2
    have log : [observe a.b.entry 244 s,observe a.b.entry 245 u,observe a.b.entry 246 w] = retryFlagLog a.b := by
      change ([⟨a.b.entry+976,4,[(.read,reg s 19+72,8)]⟩,⟨a.b.entry+980,4,[]⟩,⟨a.b.entry+984,4,[]⟩] : List Event) = _
      rw [h.conn];rfl
    rw [← log];exact steps
  have flag : ConditionHolds .EQ w.pstate = decide ((context (view (bytes a.initial.mem) a.b.connection)).retried = false) := by
    change (s.mem.read64 (reg s 19+72) &&& 2048 == 0) = _
    rw [h.conn,read_word _ _ (show (a.b.connection+72).toNat+8 ≤ 2^64 from
      e.geometry.connectionFit (d := 72) (by decide)),show wordAt (bytes s.mem) (a.b.connection+72) = BitVec.ofNat 64 (readLE (view (bytes a.initial.mem) a.b.connection) 72 8) from h.mem.connectionWord e.geometry (d := 72) (by decide)]
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,decide_eq_true_eq,retryClear]
  have run := Route.block (c := c) path (retryFlagScope e)
  unfold retryOp2 at run
  rw [flag] at run
  by_cases reject : (context (view (bytes a.initial.mem) a.b.connection)).retried = false
  · simp only [decide_eq_true_eq,if_pos reject] at run ⊢
    have target : w.pc + 220 = a.b.entry + 1204 := by
      rw [pc'];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,⟨args.key,args.len,args.finish⟩⟩
  · simp only [decide_eq_true_eq,if_neg reject] at run ⊢
    have target : w.pc + 4 = a.b.entry + 988 := by
      rw [pc'];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,⟨args.key,args.len,args.finish⟩⟩

end Quic.TPRead.ARM64
