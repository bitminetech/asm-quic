import Proofs.QuicTPReadARM64SelectSites
import Proofs.QuicTPReadDispatch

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
variable {q : Pending} {id n : Varint}

def selectFrom : Selector → Nat
  | .original => 384
  | .token => 392
  | .migration => 400
  | .preferred => 408
  | .initial => 416
  | .retry => 424

def selectBranch : Selector → Nat
  | .original => 388
  | .token => 396
  | .migration => 404
  | .preferred => 412
  | .initial => 420
  | .retry => 428

def selectNext : Selector → Nat
  | .original => 392
  | .token => 400
  | .migration => 408
  | .preferred => 416
  | .initial => 424
  | .retry => 432

def selectDest : Selector → Nat
  | .original => 772
  | .token => 848
  | .migration => 880
  | .preferred => 888
  | .initial => 900
  | .retry => 968

def selectDelta : Selector → Nat
  | .original => 384
  | .token => 452
  | .migration => 476
  | .preferred => 476
  | .initial => 480
  | .retry => 540

def selectLog (j : Selector) (b : Buffers) : List Event :=
  [⟨b.entry + BitVec.ofNat 64 (selectFrom j),selectBranch j - selectFrom j,[]⟩,
   ⟨b.entry + BitVec.ofNat 64 (selectBranch j),4,[]⟩]

theorem selectScope (j : Selector) (e : Loaded l a) : Scoped os.profile a.b (selectLog j a.b) :=
  .cons (e.geometry.observed (d := selectFrom j)
    (by rw [size os];cases j <;> decide) (by cases j <;> decide) noAccess)
  (.cons (e.geometry.observed (d := selectBranch j)
    (by rw [size os];cases j <;> decide) (by decide) noAccess) .empty)

def compared (j : Selector) (s : Arm64.State) : Arm64.State :=
  {s with pstate := (AddWithCarry64 (reg s 24) (~~~BitVec.ofNat 64 j.key) true).2,pc := s.pc+4}

def selectedPC (j : Selector) (s : Arm64.State) : Arm64.State :=
  if ConditionHolds .EQ s.pstate then {s with pc := s.pc+BitVec.ofNat 64 (selectDelta j)}
  else {s with pc := s.pc+4}

theorem compareStep (j : Selector) (e : Loaded l a)
    (h : MarkedAt a s (selectFrom j) cur wire q id.val) :
    MarkedAt a (compared j s) (selectBranch j) cur wire q id.val ∧
      Path engine os.profile a.b (selectLog j a.b) s (selectedPC j (compared j s)) := by
  have pc : (compared j s).pc = a.b.entry + BitVec.ofNat 64 (selectBranch j) := by
    have start := h.pc
    cases j <;> simp only [compared,start,BitVec.add_assoc] <;> rfl
  have keep : MarkedAt a (compared j s) (selectBranch j) cur wire q id.val := by
    exact ⟨h.frame,h.live,pc,h.sp,h.conn,h.cursor,h.stop,h.seen,h.ambient,h.mem⟩
  refine ⟨keep,?_⟩
  cases j with
  | original =>
    have steps := (selectOpStep0 e h.frame h.live h.pc).append
      (selectOpStep1 e keep.frame keep.live keep.pc)
    exact steps
  | token =>
    have steps := (selectOpStep2 e h.frame h.live h.pc).append
      (selectOpStep3 e keep.frame keep.live keep.pc)
    exact steps
  | migration =>
    have steps := (selectOpStep4 e h.frame h.live h.pc).append
      (selectOpStep5 e keep.frame keep.live keep.pc)
    exact steps
  | preferred =>
    have steps := (selectOpStep6 e h.frame h.live h.pc).append
      (selectOpStep7 e keep.frame keep.live keep.pc)
    exact steps
  | initial =>
    have steps := (selectOpStep8 e h.frame h.live h.pc).append
      (selectOpStep9 e keep.frame keep.live keep.pc)
    exact steps
  | retry =>
    have steps := (selectOpStep10 e h.frame h.live h.pc).append
      (selectOpStep11 e keep.frame keep.live keep.pc)
    exact steps

theorem comparedFlag (j : Selector) (s : Arm64.State) (key : reg s 24 = BitVec.ofNat 64 id.val) :
    ConditionHolds .EQ (compared j s).pstate = decide (id.val = j.key) := by
  have cmp (x y : Address) :
      ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2 = decide (x = y) := by
    apply Bool.eq_iff_iff.mpr
    simp [ConditionHolds,AddWithCarry64,← BitVec.toNat_inj]
    have := x.isLt
    have := y.isLt
    omega
  change ConditionHolds .EQ (AddWithCarry64 (reg s 24) (~~~BitVec.ofNat 64 j.key) true).2 = _
  rw [cmp,key]
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq,Selector.compare]


theorem selectCase (j : Selector) (e : Loaded l a) (c : Children Arm64.State)
    (h : MarkedAt a s (selectFrom j) cur wire q id.val) (args : Payload a s cur id n) :
    ∃ t, Route engine os.profile a.b c ((selectLog j a.b).map Observation.step) s t ∧
      MarkedAt a t (if id.val = j.key then selectDest j else selectNext j) cur wire q id.val ∧
      Payload a t cur id n := by
  obtain ⟨keep,path⟩ := compareStep j e h
  have data : Payload a (compared j s) cur id n := by
    cases j <;> exact ⟨args.key,args.len,args.finish⟩
  have run := Route.block (c := c) path (selectScope j e)
  unfold selectedPC at run
  rw [comparedFlag j s args.key] at run
  by_cases hit : id.val = j.key
  · simp only [decide_eq_true_eq,if_pos hit] at run ⊢
    have target : (compared j s).pc + BitVec.ofNat 64 (selectDelta j) =
        a.b.entry + BitVec.ofNat 64 (selectDest j) := by
      rw [keep.pc];simp only [BitVec.add_assoc];cases j <;> rfl
    rw [target] at run
    exact ⟨_,run,⟨keep.frame,keep.live,rfl,keep.sp,keep.conn,keep.cursor,keep.stop,
      keep.seen,keep.ambient,keep.mem⟩,⟨data.key,data.len,data.finish⟩⟩
  · simp only [decide_eq_true_eq,if_neg hit] at run ⊢
    have target : (compared j s).pc + 4 = a.b.entry + BitVec.ofNat 64 (selectNext j) := by
      rw [keep.pc,BitVec.add_assoc];cases j <;> rfl
    rw [target] at run
    exact ⟨_,run,⟨keep.frame,keep.live,rfl,keep.sp,keep.conn,keep.cursor,keep.stop,
      keep.seen,keep.ambient,keep.mem⟩,⟨data.key,data.len,data.finish⟩⟩

end Quic.TPRead.ARM64
