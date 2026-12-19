import Proofs.QuicTPReadARM64LimitSites
import Proofs.QuicTPReadLimit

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

structure Scalar (a : Invocation os) (s : Arm64.State) (key : Nat) (last : Address) (n : Varint) : Prop where
  args : IntegerArgs a s key last
  value : reg s 1 = (BitVec.ofNat 64 n.val)

def limitFrom : LimitTest → Nat
  | .idle => 552
  | .udp => 568
  | .maxData => 592
  | .localStream => 608
  | .remoteStream => 624
  | .streams => 640
  | .uniStreams => 668
  | .exponent => 692
  | .delay => 716
  | .cidLimit => 748

def limitBranch : LimitTest → Nat
  | .idle => 556
  | .udp => 572
  | .maxData => 596
  | .localStream => 612
  | .remoteStream => 628
  | .streams => 644
  | .uniStreams => 672
  | .exponent => 696
  | .delay => 720
  | .cidLimit => 752

def limitHit : LimitTest → Nat
  | .idle => 560
  | .udp => 576
  | .maxData => 600
  | .localStream => 616
  | .remoteStream => 632
  | .streams => 648
  | .uniStreams => 676
  | .exponent => 700
  | .delay => 724
  | .cidLimit => 756

def limitNext : LimitTest → Nat
  | .idle => 568
  | .udp => 592
  | .maxData => 608
  | .localStream => 624
  | .remoteStream => 640
  | .streams => 668
  | .uniStreams => 692
  | .exponent => 716
  | .delay => 748
  | .cidLimit => 1068

def limitDelta : LimitTest → Nat
  | .idle => 12
  | .udp => 20
  | .maxData => 12
  | .localStream => 12
  | .remoteStream => 12
  | .streams => 24
  | .uniStreams => 20
  | .exponent => 20
  | .delay => 28
  | .cidLimit => 316

def limitLog (j : LimitTest) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (limitFrom j),4,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (limitBranch j),4,[]⟩]

theorem limitScope (j : LimitTest) (e : Loaded l a) : Scoped os.profile a.b (limitLog j a.b) :=
  .cons (e.geometry.observed (d := limitFrom j)
    (by rw [size os];cases j <;> decide) (by decide) noAccess)
  (.cons (e.geometry.observed (d := limitBranch j)
    (by rw [size os];cases j <;> decide) (by cases j <;> decide) noAccess) .empty)

def limitCmp (j : LimitTest) (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 24) (~~~BitVec.ofNat 64 j.key) true).2,pc := s.pc+4}

def limitJump (j : LimitTest) (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .NE s.pstate then
    {s with pc := s.pc + BitVec.ofNat 64 (limitDelta j)}
  else {s with pc := s.pc + 4}

theorem limitSteps (j : LimitTest) (e : Loaded l a)
    (h : LoopAt a s (limitFrom j) cur wire q) :
    Path engine os.profile a.b (limitLog j a.b) s (limitJump j (limitCmp j s)) := by
  have pc : (limitCmp j s).pc = a.b.entry + BitVec.ofNat 64 (limitBranch j) := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];cases j <;> rfl
  cases j with
  | idle =>
    have steps := (limitOpStep0 e h.frame h.live h.pc).append
      (limitOpStep1 (s := limitOp0 s) e h.frame h.live pc)
    exact steps
  | udp =>
    have steps := (limitOpStep2 e h.frame h.live h.pc).append
      (limitOpStep3 (s := limitOp2 s) e h.frame h.live pc)
    exact steps
  | maxData =>
    have steps := (limitOpStep4 e h.frame h.live h.pc).append
      (limitOpStep5 (s := limitOp4 s) e h.frame h.live pc)
    exact steps
  | localStream =>
    have steps := (limitOpStep6 e h.frame h.live h.pc).append
      (limitOpStep7 (s := limitOp6 s) e h.frame h.live pc)
    exact steps
  | remoteStream =>
    have steps := (limitOpStep8 e h.frame h.live h.pc).append
      (limitOpStep9 (s := limitOp8 s) e h.frame h.live pc)
    exact steps
  | streams =>
    have steps := (limitOpStep10 e h.frame h.live h.pc).append
      (limitOpStep11 (s := limitOp10 s) e h.frame h.live pc)
    exact steps
  | uniStreams =>
    have steps := (limitOpStep12 e h.frame h.live h.pc).append
      (limitOpStep13 (s := limitOp12 s) e h.frame h.live pc)
    exact steps
  | exponent =>
    have steps := (limitOpStep14 e h.frame h.live h.pc).append
      (limitOpStep15 (s := limitOp14 s) e h.frame h.live pc)
    exact steps
  | delay =>
    have steps := (limitOpStep16 e h.frame h.live h.pc).append
      (limitOpStep17 (s := limitOp16 s) e h.frame h.live pc)
    exact steps
  | cidLimit =>
    have steps := (limitOpStep18 e h.frame h.live h.pc).append
      (limitOpStep19 (s := limitOp18 s) e h.frame h.live pc)
    exact steps

theorem limitCase (j : LimitTest) (e : Loaded l a) (c : Children Arm64.State)
    (h : LoopAt a s (limitFrom j) cur wire q)
    (data : Scalar a s key last n) (known : key ≤ 16) :
    ∃ t, Route engine os.profile a.b c ((limitLog j a.b).map Observation.step) s t ∧
      LoopAt a t (if key ≠ j.key then limitNext j else limitHit j) cur wire q ∧
      Scalar a t key last n := by
  let u := limitCmp j s
  have pc : u.pc = a.b.entry + BitVec.ofNat 64 (limitBranch j) := by
    change s.pc+4 = _
    rw [h.pc,BitVec.add_assoc];cases j <;> rfl
  have run := Route.block (c := c) (limitSteps j e h) (limitScope j e)
  have cond : ConditionHolds .NE u.pstate = decide (key ≠ j.key) := by
    change ConditionHolds .NE (AddWithCarry64 (reg s 24) (~~~BitVec.ofNat 64 j.key) true).2 = _
    rw [cmpNE,data.args.tag]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq]
    exact j.compare known
  change Route engine os.profile a.b c _ s (limitJump j u) at run
  unfold limitJump at run
  rw [cond] at run
  by_cases miss : key ≠ j.key
  · simp only [decide_eq_true_eq,if_pos miss] at run ⊢
    have target : u.pc + BitVec.ofNat 64 (limitDelta j) =
        a.b.entry + BitVec.ofNat 64 (limitNext j) := by
      rw [pc];simp only [BitVec.add_assoc];cases j <;> rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,h.seen,h.ambient,h.mem⟩,
      ⟨⟨data.args.tag,data.args.finish⟩,data.value⟩⟩
  · simp only [decide_eq_true_eq,if_neg miss] at run ⊢
    have target : u.pc + 4 =
        a.b.entry + BitVec.ofNat 64 (limitHit j) := by
      rw [pc];simp only [BitVec.add_assoc];cases j <;> rfl
    rw [target] at run
    exact ⟨_,run,⟨h.frame,h.live,rfl,h.sp,h.conn,h.cursor,h.stop,h.seen,h.ambient,h.mem⟩,
      ⟨⟨data.args.tag,data.args.finish⟩,data.value⟩⟩

end Quic.TPRead.ARM64
