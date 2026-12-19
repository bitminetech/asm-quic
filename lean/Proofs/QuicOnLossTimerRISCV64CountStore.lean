import Proofs.QuicOnLossTimerRISCV64CountCheck
import Proofs.QuicOnLossTimerWords

noncomputable section
namespace Quic.OnLossTimer.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.Baseline (Region Equal)
open Quic.HeapAlloc (Bytes Heap Block Write readLE)
open Quic.HeapFree.Registered (Event inside returnPC)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnLossTimer.Registered
open Quic.StreamFree.Registered (wordAt written wordWritten wordPreserved Spill submem subvalid)

set_option maxRecDepth 25000
set_option maxHeartbeats 6000000
set_option linter.unusedSimpArgs false

variable {a : Invocation} {load : Load .linuxRV} {s t : RAMMachine}

open Quic.SetLossTimer (Space spaceBase unset)
variable {pc : Nat} {i : Address} {best : Option Space} {q : Space}

variable {r : SentRing}

def countStoreLog (p : Buffers) : List Event :=
  [⟨p.entry + 346, 4, []⟩,
   ⟨p.entry + 350, 4, [(.write, backoffAddr p,8)]⟩]

theorem countStoreScope (e : Loaded load a) :
    Scoped .linuxRV a.b (countStoreLog a.b) := by
  have g := e.geometry
  have len : (a.b.code .linuxRV).size = 390 := rfl
  refine Scoped.cons (g.observed (d := 346) (w := 4) (by rw [len];decide) (by decide) noAccess) ?_
  refine Scoped.cons (g.observed (d := 350) (w := 4) (by rw [len];decide) (by decide) (singleAccess (show Allowed .linuxRV a.b (.write, backoffAddr a.b,8) from .inl g.backoff))) ?_
  exact Scoped.empty

theorem countStore (e : Loaded load a) (inc : oldCount a.b (original a) ≠ unset)
    (c : Updated a s 346 (rewound a.b (original a) q r)) (src : HasWord s 5 (oldCount a.b (original a) + 1)) :
    ∃ t, Runs a (countStoreLog a.b) s t ∧ Updated a t 354 (probed a.b (original a) q r) := by
  rw [probed_succ inc]
  have g := e.geometry
  have area := g.backoff
  let value := oldCount a.b (original a) + 1
  have bank : Saved a (bytes a s) := c.bank
  have writtenBank := bank.stateStore e area value
  have writtenView := c.view.written_both (backoffAddr a.b) value
  have p129 := c.here
  rw [e.caller] at p129
  have lhs129 : HasWord s 9 (a.b.connection) := c.conn
  obtain ⟨r129,p130⟩ := one_addi e p129 (by decide) (src := 9) (dst := 31) (.inr (validReg _ (by decide))) (validReg _ (by decide)) (by simp [xreg,duringCall,volatileReg,ScratchRegister]) _ lhs129 2047 rfl
  let u130 := regStep load.actualEntry 346 s 31 (a.b.connection + 2047)
  change At (a := a) load u130 350 at p130
  have ptr : HasWord u130 31 (a.b.connection + 2047) := word_set (n := 31) (validReg _ (by decide)) _
  have data : HasWord u130 5 value := src.regKeep (by decide)
  have w := c.view.counter g
  have wr : canWrite a.b (backoffAddr a.b) 8 := ⟨by decide,w.align,.inl area⟩
  obtain ⟨r130,p131⟩ := one_store8 e p130 (by decide) (base := 31) (src := 5)
    (.inr (validReg _ (by decide))) (.inr (validReg _ (by decide))) _ value (backoffAddr a.b) ptr data 249 rfl (by rw [BitVec.add_assoc];rfl) wr w.align
  let t := storeStep load.actualEntry 350 u130 (a.physical (backoffAddr a.b)) 8 (value.setWidth 64)
  change At (a := a) load t 354 at p131
  obtain ⟨fr,eq⟩ := store_at e (s := u130) (c.framed.mem p130.frame rfl)
    p131.frame wr (w := value) (off := 350) rfl
  change bytes a t = written (bytes a s) _ _ at eq
  rw [←eq] at writtenBank writtenView
  have seen : reg u130 .x31 = a.b.connection + 2047 := by
    have eq : u130.regs.get? .x31 = some (a.b.connection + 2047) := ptr
    simp [reg,eq]
  have path := r129.append r130
  simp only [observe,e.width,seen,BitVec.add_assoc,List.cons_append,List.nil_append] at path
  refine ⟨t,?_,⟨⟨?_,(c.sp.regKeep (by decide)).storeKeep,writtenBank,fr⟩,writtenView,
    (c.state.regKeep (by decide)).storeKeep,(c.conn.regKeep (by decide)).storeKeep⟩⟩
  · unfold countStoreLog
    rw [e.entry];exact path
  · rw [e.caller];exact p131

def countLog (a : Invocation) :=
  if oldCount a.b (original a) = unset then countCheckLog a.b else countCheckLog a.b ++ countStoreLog a.b

theorem advanceCount (e : Loaded load a)
    (c : Updated a s 332 (rewound a.b (original a) q r)) :
    ∃ t, Runs a (countLog a) s t ∧ Scoped .linuxRV a.b (countLog a) ∧
      Updated a t 354 (probed a.b (original a) q r) := by
  obtain ⟨u,run,here,src⟩ := countCheck e c
  by_cases sat : oldCount a.b (original a) = unset
  · rw [if_pos sat] at here
    rw [countLog,if_pos sat,probed_same e.geometry sat]
    exact ⟨u,run,countCheckScope e,here⟩
  · rw [if_neg sat] at here
    obtain ⟨t,store,final⟩ := countStore e sat here src
    rw [countLog,if_neg sat]
    exact ⟨t,run.append store,(countCheckScope e).append (countStoreScope e),final⟩

end Quic.OnLossTimer.RISCV64
