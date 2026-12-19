import Proofs.QuicTPReadARM64IntegerCheckSites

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

def exactLog (b : Buffers) : List Event :=
  [⟨b.entry+544,4,[]⟩,
   ⟨b.entry+548,4,[]⟩]

theorem exactScope (e : Loaded l a) : Scoped os.profile a.b (exactLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 544)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 548)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

theorem checkEnd {ptr value : Address} (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s 544 cur wire q) (args : IntegerArgs a s key last)
    (pos : reg s 0 = ptr) (val : reg s 1 = value) :
    ∃ t, Route engine os.profile a.b c ((exactLog a.b).map Observation.step) s t ∧
      LoopAt a t (if ptr ≠ last then 1204 else 552) cur wire q ∧
      IntegerArgs a t key last ∧ reg t 1 = value := by
  let u := exactOp0 s
  have pc : u.pc = a.b.entry + 548 := by
    change s.pc + 4 = _
    rw [h.pc,BitVec.add_assoc];rfl
  have steps := (exactOpStep0 e h.frame h.live h.pc).append
    (exactOpStep1 (s := u) e h.frame h.live pc)
  have path : Path engine os.profile a.b (exactLog a.b) s (exactOp1 u) := by
    exact steps
  have run := Route.block (c := c) path (exactScope e)
  have cond : ConditionHolds .NE u.pstate = decide (ptr ≠ last) := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 0) (~~~reg s 26) true).2 = _
    rw [cmpNE,pos,args.finish]
  unfold exactOp1 at run
  rw [cond] at run
  by_cases bad : ptr ≠ last
  · simp only [decide_eq_true_eq,if_pos bad] at run ⊢
    have target : u.pc + 656 = a.b.entry + 1204 := by
      rw [pc];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,⟨args.tag,args.finish⟩,val⟩
  · simp only [decide_eq_true_eq,if_neg bad] at run ⊢
    have target : u.pc + 4 = a.b.entry + 552 := by
      rw [pc];simp only [BitVec.add_assoc];rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,
      h.seen,h.ambient,h.mem⟩,⟨args.tag,args.finish⟩,val⟩

end Quic.TPRead.ARM64
