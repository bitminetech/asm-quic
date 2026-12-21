import Proofs.QuicStreamTellARM64Budget

namespace Quic.StreamTell.ARM64
open Quic.Baseline Quic.StreamTell.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

open Arm64
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

open Quic.TPWrite.ARM64 (read_word)
open Quic.StreamFree.Registered (subvalid)

private theorem atMost (x y : Address) :
    ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 = decide (x.toNat ≤ y.toNat) := by
  have h : ConditionHolds .LS (AddWithCarry64 x (~~~y) true).2 =
      (ConditionHolds .CC (AddWithCarry64 x (~~~y) true).2 ||
       ConditionHolds .EQ (AddWithCarry64 x (~~~y) true).2) := by
    simp [ConditionHolds]
  rw [h,unsignedBelow,cursorEq]
  apply Bool.eq_iff_iff.mpr
  simp only [Bool.or_eq_true,decide_eq_true_eq,← BitVec.toNat_inj]
  omega

def selectAllLog (b : Buffers) : List Event :=
  [⟨b.entry+308,4,[]⟩,
   ⟨b.entry+312,4,[]⟩]

theorem selectAllScope (e : Loaded l a) : Scoped os.profile a.b (selectAllLog a.b) := by
  have g := e.geometry
  refine Scoped.cons (g.observed (d := 308)
    (by rw [size os];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 312)
    (by rw [size os];decide) (by decide) noAccess) ?_
  exact .empty

def sizePC : Nat := 316
def selectLog (b : Buffers) (_room _len : Nat) :=
  selectAllLog b

theorem selectScope (e : Loaded l a) (room len : Nat) :
    Scoped os.profile a.b (selectLog a.b room len) := by
  exact selectAllScope e

theorem selectLength (e : Loaded l a) {u0 : Arm64.State} {room len : Nat} {off ptr : Address}
    (act : Active a u0 selectPC)
    (small : room < 2^64) (sizeBound : len < 2^64)
    (head : HeadReg u0 off) (base : BlockReg u0 ptr)
    (high : reg u0 23 = BitVec.ofNat 64 (budget room)) (n : reg u0 24 = BitVec.ofNat 64 len) :
    ∃ t, Path engine os.profile a.b (selectLog a.b room len) u0 t ∧
      (bytes t.mem) = (bytes u0.mem) ∧ Active a t sizePC ∧
      HeadReg t off ∧ BlockReg t ptr ∧ reg t 24 = BitVec.ofNat 64 (portion room len) := by
  have compare : (BitVec.ofNat 64 len).toNat ≤ (BitVec.ofNat 64 (budget room)).toNat ↔
      len ≤ budget room := choosePortion small sizeBound
  have p0 : u0.pc = a.b.entry+308 := act.pc
  have r0 := at_inst308 (s := u0) e act.frame act.live p0
  let u1 := inst308 u0
  change Path engine os.profile a.b [⟨a.b.entry+308,4,[]⟩] u0 u1 at r0
  have p1 : u1.pc = a.b.entry+312 := by
    change u0.pc+4 = _
    rw [p0,BitVec.add_assoc];rfl
  have r1 := at_inst312 (s := u1) e act.frame act.live p1
  let u2 := inst312 u1
  change Path engine os.profile a.b [⟨a.b.entry+312,4,[]⟩] u1 u2 at r1
  have p2 : u2.pc = a.b.entry+316 := by
    change u1.pc+4 = _
    rw [p1,BitVec.add_assoc];rfl
  have test : ConditionHolds .LS u1.pstate = decide (len ≤ budget room) := by
    change ConditionHolds .LS (AddWithCarry64 (reg u0 24) (~~~(reg u0 23)) true).2 = _
    rw [atMost,n,high]
    exact Bool.eq_iff_iff.mpr (by simp only [decide_eq_true_eq,compare])
  refine ⟨u2,r0.append r1,rfl,⟨act.frame,p2,act.sp,act.arena,act.actions,act.stream,
    act.connection,act.freed,act.live,act.vectors,act.platform⟩,head,base,?_⟩
  change (if ConditionHolds .LS u1.pstate then reg u0 24 else reg u0 23) = _
  simp only [test,decide_eq_true_eq,n,high,portion]
  split
  · rw [Nat.min_eq_left (by assumption)]
  · rw [Nat.min_eq_right (by omega)]

end Quic.StreamTell.ARM64
