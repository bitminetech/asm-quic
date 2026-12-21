import Proofs.QuicFramesOutRISCV64RegularCost
import Proofs.QuicFramesOutRISCV64SaveCrypto
import Proofs.QuicFramesOutRISCV64MoveUtil
import Proofs.QuicFramesOutCryptoPlan

noncomputable section
namespace Quic.FramesOut.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load Profile)
open Quic.FramesOut.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 7000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
variable {n : Nat}

open Quic.HeapFree.RISCV64 (Condition)

variable {q : Quic.FramesOut.State}


def offsetEnd (b : Buffers) (q : Quic.FramesOut.State) :=
  q.app.wire.length + 1 + (VarField.offset.encoded b).length

def offsetState (b : Buffers) (q : Quic.FramesOut.State) :=
  extend (extend q [6]) (VarField.offset.encoded b)

theorem offsetLength (b : Buffers) (q : Quic.FramesOut.State) :
    (offsetState b q).app.wire.length = offsetEnd b q := by
  simp only [offsetState,offsetEnd,extend,List.length_append,List.length_singleton]

structure AfterOffset (l : Load .linuxRV) (a : Invocation) (s : RAMMachine) (q : Quic.FramesOut.State) : Prop where
  active : Active l a s 632 (q.app.wire.length + 1)
  dst : HasWord s 10 (a.b.atByte (offsetEnd a.b q))
  state : ∃ m, Installed .linuxRV a.b m (bytes a s) (cryptoSlots a q) ∧
    DataView .linuxRV a.b (bytes a a.initial) m (offsetState a.b q)

noncomputable def offsetTrace (α : Type) (a : Invocation) (q : Quic.FramesOut.State) :
    List (Observation (Sum PutLog α)) :=
  ((minLog a.b q ++ cryptoTagLog a.b q.app.wire.length ++ saveCryptoLog a.b ++
    stageOffsetLog .linuxRV a.b).map Observation.step ++ fieldLog α a.b a.calls .offset) ++
    (offsetCopyLog a.b (q.app.wire.length + 1)).map Observation.step

theorem throughOffset (e : Loaded l a) (z : PutImage a) (rest : Children RAMMachine)
    (start : Live l a s 522 q) (budget : BudgetReg a.b s q)
    (go : emitCrypto a.b q = true) (sent : q.sent = a.b.cryptoSent) :
    ∃ t, Route engine .linuxRV a.b (varintChildren a z rest) (offsetTrace rest.Log a q) s t ∧
      AfterOffset l a t q := by
  have g := e.geometry
  have room : 11 < 1184 - (a.b.start + q.app.wire.length) :=
    ((cryptoCondition a.b (bytes a a.initial) q).mp go).2.2
  have fit : a.b.start + q.app.wire.length < 1184 := by omega
  have enough : a.b.start + (q.app.wire.length+1) + (VarField.offset.encoded a.b).length ≤ 1184 := by
    have := VarField.offset.small a.b
    omega
  obtain ⟨u,first,atTag,picked⟩ := selectMin e start budget go
  obtain ⟨v,tag,active,wrote,kept⟩ := cryptoTag e atTag.1 fit picked
  obtain ⟨_,m,bank,dv⟩ := atTag
  obtain ⟨m₁,b₁,d₁⟩ := bank.extendView g dv (xs := [6]) fit wrote.single
  obtain ⟨w,save,ready,slots,dest,num⟩ := saveCrypto e active b₁ kept
  rw [sent,← VarField.numberOffset g] at num
  obtain ⟨y,stage,grant⟩ := stageOffset e ready slots (cryptoPutRoom a q) dest num
  obtain ⟨r,path,out⟩ := throughPut e z rest grant
  obtain ⟨t,m₂,copy,scope,h,b₂,placed,ptr⟩ := transferOffset e out enough
  have len : (extend q [6]).app.wire.length = q.app.wire.length + 1 := by simp [extend]
  have write : Quic.StreamFrame.Registered.Placed m₁ m₂
      (a.b.atByte (extend q [6]).app.wire.length) (VarField.offset.encoded a.b) := by
    rw [len];exact placed
  have data := d₁.append g (by rw [len];exact enough) write
  have pre := ((first.append tag).append save).append stage
  have permit := (((minScope e q).append (cryptoTagScope e fit)).append
    (saveCryptoScope e)).append (stageOffsetScope e)
  exact ⟨t,.append (.append (.block pre permit) path) (.block copy scope),h,ptr,m₂,b₂,data⟩

theorem offsetCost {α : Type} (charge : α → Nat) (a : Invocation) (q : Quic.FramesOut.State) :
    cost (varintCharge charge) (offsetTrace α a q) ≤ 152 := by
  have tag : (cryptoTagLog a.b q.app.wire.length).length ≤ 3 := Nat.le_of_ble_eq_true rfl
  have save : (saveCryptoLog a.b).length ≤ 4 := Nat.le_of_ble_eq_true rfl
  have stage : (stageOffsetLog .linuxRV a.b).length ≤ 7 := Nat.le_of_ble_eq_true rfl
  have transfer : (offsetCopyLog a.b (q.app.wire.length+1)).length ≤ 66 := by
    exact copyBound _ _ _ _ (VarField.offset.small _)
  have := minLength a.b q
  simp only [offsetTrace,costAppend,costSteps,List.length_append,fieldCost]
  omega

end Quic.FramesOut.RISCV64
