import Proofs.QuicAckFrameARM64Header

namespace Quic.AckFrame.ARM64

open Arm64
open Quic.Baseline Quic.AckFrame.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.StreamAdvance.ARM64 (MemoryFrame)
open Quic.HeapAlloc (Bytes readLE Write)
open Quic.HeapFree.Registered (Event inside)
open Quic.Put24.Contract (Load Profile)

set_option maxRecDepth 30000
set_option maxHeartbeats 3500000


open EthLib.Networking.Quic (Varint)
open Quic.HeapAlloc.Registered (offset_in)
variable {os : OS} {l : Load os.profile} {a : Invocation os} {s t : State}
    {k : Fin 6} {v : Varint}


variable {x : Input} {i n : Nat}

open Quic.Put24.Contract (Profile)
variable {bs : List UInt8} {r : Interval}

variable {prev : Interval} {rs : List Interval}
def guardLog (b : Buffers) : List Event :=
  [⟨b.entry + 448,4,[]⟩]

def nextRange (n : Nat) := if n = 0 then 628 else 452

theorem guardStep (e : Loaded l a) (p112 : At a s 448) (q : Accum a x i n bs s)
    (bound : n ≤ 11) :
    ∃ t, Runs a (guardLog a.b) s t ∧ At a t (nextRange n) ∧ Accum a x i n bs t := by
  have val : (BitVec.ofNat 64 n).toNat = n := Nat.mod_eq_of_lt (by omega)
  have eq : BitVec.ofNat 64 n = (0 : Address) ↔ n = 0 := by
    rw [← BitVec.toNat_inj,val];rfl
  have run := site112 e p112
  have left : reg s 23 = BitVec.ofNat 64 n := q.cursor.left
  unfold opb40005b7 at run
  have eq' : (reg s 23 == 0#64) = true ↔ n = 0 := by
    rw [beq_iff_eq,left];exact eq
  simp only [eq'] at run
  rw [nextRange]
  split
  next zero =>
    rw [if_pos zero] at run
    refine ⟨_,run,⟨?_,p112.live,p112.frame⟩,q.same rfl rfl rfl rfl (fun _ _ => rfl)⟩
    change s.pc + 180 = _
    rw [p112.pc,BitVec.add_assoc];rfl
  next nz =>
    rw [if_neg nz] at run
    refine ⟨_,run,⟨?_,p112.live,p112.frame⟩,q.same rfl rfl rfl rfl (fun _ _ => rfl)⟩
    change s.pc + 4 = _
    rw [p112.pc,BitVec.add_assoc];rfl

theorem guardScope (e : Loaded l a) :
    Scoped os.profile a.b (guardLog a.b) := by
  have g := e.geometry
  have len : (a.b.code os.profile).size = 672 := by cases os <;> rfl
  unfold guardLog
  refine Scoped.cons (g.observed (d := 448) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  exact Scoped.empty

end Quic.AckFrame.ARM64
