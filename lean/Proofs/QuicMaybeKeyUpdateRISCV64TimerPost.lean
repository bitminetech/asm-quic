import Proofs.QuicMaybeKeyUpdateRISCV64TimerFrame

noncomputable section
namespace Quic.MaybeKeyUpdate.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM Quic.RISCV64.WordRAM
open Quic.TlsHash.RISCV64
open Quic.HeapFree.Registered (Event)
open Quic.HeapFree.RISCV64 (reg StoreGrant patch)
open Quic.MaybeKeyUpdate.Registered
open Quic.MessageHash

set_option maxRecDepth 40000
set_option maxHeartbeats 600000
set_option linter.unusedSimpArgs false

variable {p : Placement} {base a b : Address} {s t u : RAMMachine} {perm : Native.Rights}

open Quic.HkdfExtract (within atByte inside)
open Quic.KeyUpdate (writable Outside Framed Covers)
open Quic.NextRxKeys.RISCV64 (wordRead)
variable {i j k n off : Nat} {v x y : RAMMachine} {z w : Address}

open Quic.PhaseStart.RISCV64 (Runs Resources ptoInputs nextPN)
open Quic.CrxTouches.Registered (read64)

def timerWords (q : Clock) : Quic.PTOPeriodUncapped.PublicWords := ⟨2,q.smooth,q.variance,q.maxDelay,q.count⟩

theorem timerValues (p : Placement) (base : Address) (s v : RAMMachine) :
    let q := clock (conn s) (statePtr s) (view p v).byteAt
    let c := timer base s v
    nextPN (placement p) c = q.nextPN ∧ Quic.PhaseStart.RISCV64.snapshot (placement p) c = q.now ∧
      ptoInputs (placement p) c = timerWords q := by
  simp only [nextPN,Quic.PhaseStart.RISCV64.snapshot,ptoInputs,wordRead]
  exact ⟨rfl,rfl,rfl⟩

theorem Called.public (c : Called p base s u v) (e : Entry p base s perm) (r : Started p base s t)
    (h : Changed p base s t u) :
    Quic.PhaseStart.RISCV64.snapshot (placement p) (timer base s v) = (timing p s).now ∧
    ptoInputs (placement p) (timer base s v) = timerWords (timing p s) := by
  have f : Framed (bottom s) 2096 (pointers base s) (view p s).byteAt (view p v).byteAt := by
    intro a free no
    have mem : (view p v).byteAt a = (view p u).byteAt a := by unfold view;rw [c.mem]
    exact mem.trans ((h.rotated.frame a (fun j => free (by unfold within at *;omega)) no).trans
      (r.toReady.outside e a free))
  have same : Quic.MaybeKeyUpdate.clock (conn s) (statePtr s) (view p v).byteAt = timing p s :=
    clockEq (p:=pointers base s) (m:=(view p s).byteAt) (t:=(view p v).byteAt) e.layout f
  have same' := (timerValues p base s v).2
  exact ⟨same'.1.trans (congrArg Clock.now same),same'.2.trans (congrArg timerWords same)⟩

theorem Called.written (c : Called p base s u v) (e : Entry p base s perm) (gr : Grants p base s perm)
    (h : Changed p base s t u) {l} (exec : Runs (placement p) (timer base s v) x l) :
    Written p base s x ∧ HasWord x 10 0 ∧
    Timer (bottom s) 2096 (conn s) (statePtr s) (view p v).byteAt (view p x).byteAt := by
  have g := gr.phase v c.frame
  obtain ⟨first,deadline⟩ := exec.outputs (c.entry e gr)
  obtain ⟨_,_,_,_,_,_,f,pc,_,sp,ok,_⟩ := exec
  have recent := timerFrame (v:=v) e f
  have slots : Slots p s v 13 := by
    intro i hi;unfold view;rw [c.mem];exact h.slots i hi
  have full : AccessFrame s x (writes p s) :=
    accessTrans c.frame (expandFrame recent (fun _ j => .inr j))
  refine ⟨⟨⟨pc,full⟩,sp,keepSlots e slots recent⟩,ok,⟨?_,?_,?_⟩⟩
  · rw [←wordRead]
    exact first.trans (timerValues p base s v).1
  · obtain ⟨_,now,inputs⟩ := timerValues p base s v
    rw [now,inputs] at deadline
    rw [←wordRead]
    exact deadline
  · intro a far nt
    exact congrArg (fun z : Option (BitVec 8) => z.getD 0) (f.ram _ (timerFar e g far nt))

end Quic.MaybeKeyUpdate.RISCV64
