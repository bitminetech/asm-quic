import Proofs.QuicFramesOutARM64RegularCost
import Proofs.QuicFramesOutARM64SaveCrypto
import Proofs.QuicFramesOutCryptoPlan

namespace Quic.FramesOut.ARM64
open Quic.Baseline Quic.FramesOut.Registered
open Quic.Put24.Contract (Load Profile)
open Quic.HeapFree.Registered (Event)
open Quic.HeapAlloc (Bytes)

set_option maxRecDepth 50000
set_option maxHeartbeats 5000000

variable {os : OS} {l : Load os.profile} {a : Invocation os}

variable {s : Arm64.State}
open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_in)
open Quic.StreamFree.Registered (subvalid subinside submem)
variable {m : Bytes}

open Quic.StreamFree.Registered (wordAt)
open Quic.TPWrite.ARM64 (read_word)
open Arm64 (ConditionHolds AddWithCarry64)
variable {n : Nat}

variable {q : Quic.FramesOut.State}


def offsetEnd (b : Buffers) (q : Quic.FramesOut.State) :=
  q.app.wire.length + 1 + (VarField.offset.encoded b).length

def offsetState (b : Buffers) (q : Quic.FramesOut.State) :=
  extend (extend q [6]) (VarField.offset.encoded b)

theorem offsetLength (b : Buffers) (q : Quic.FramesOut.State) :
    (offsetState b q).app.wire.length = offsetEnd b q := by
  simp only [offsetState,offsetEnd,extend,List.length_append,List.length_singleton]

structure AfterOffset (a : Invocation os) (s : Arm64.State) (q : Quic.FramesOut.State) : Prop where
  active : Active a s 744 (q.app.wire.length + 1)
  dst : reg s 0 = a.b.atByte (offsetEnd a.b q)
  state : ∃ m, Installed os.profile a.b m (bytes s.mem) (cryptoSlots a q) ∧
    DataView os.profile a.b (bytes a.initial.mem) m (offsetState a.b q)

noncomputable def offsetTrace (α : Type) (a : Invocation os) (q : Quic.FramesOut.State) :
    List (Observation (Sum PutLog α)) :=
  ((minLog a.b q ++ cryptoTagLog a.b q.app.wire.length ++ saveCryptoLog os.profile a.b ++
    stageOffsetLog os.profile a.b).map Observation.step ++ fieldLog α os.profile a.b a.calls .offset) ++
    (offsetCopyLog os.profile a.b (q.app.wire.length + 1)).map Observation.step

theorem throughOffset (e : Loaded l a) (z : PutImage a) (rest : Children Arm64.State)
    (start : Live a s 632 q) (budget : BudgetReg a.b s q)
    (go : emitCrypto a.b q = true) (sent : q.sent = a.b.cryptoSent) :
    ∃ t, Route engine os.profile a.b (varintChildren a rest) (offsetTrace rest.Log a q) s t ∧
      AfterOffset a t q := by
  have g := e.geometry
  have room : 11 < 1184 - (a.b.start + q.app.wire.length) :=
    ((cryptoCondition a.b (bytes a.initial.mem) q).mp go).2.2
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

theorem offsetCost {α : Type} (charge : α → Nat) (a : Invocation os) (q : Quic.FramesOut.State) :
    cost (varintCharge charge) (offsetTrace α a q) ≤ 152 := by
  have tag : (cryptoTagLog a.b q.app.wire.length).length ≤ 3 := Nat.le_of_ble_eq_true rfl
  have save : (saveCryptoLog os.profile a.b).length ≤ 4 := Nat.le_of_ble_eq_true rfl
  have stage : (stageOffsetLog os.profile a.b).length ≤ 7 := Nat.le_of_ble_eq_true rfl
  have transfer : (offsetCopyLog os.profile a.b (q.app.wire.length+1)).length ≤ 66 := by
    have := VarField.offset.small a.b
    have feed : (feedOffsetLog os.profile a.b).length ≤ 6 := Nat.le_of_ble_eq_true rfl
    simp only [offsetCopyLog,List.length_append,copyCost,List.length_singleton]
    omega
  have := minLength a.b q
  simp only [offsetTrace,costAppend,costSteps,List.length_append,fieldCost]
  omega

end Quic.FramesOut.ARM64
