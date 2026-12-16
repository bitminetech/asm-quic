import Expected.QuicDetectLossX86Checked
import Proofs.QuicPersistentCongestionX86_64Equal
import Expected.QuicDetectLossX86PCEnv
import Proofs.QuicDetectLossFinalPost
import Proofs.QuicDetectLossFinalEffect
import Proofs.QuicCCLostX86_64Baseline
import Expected.QuicDetectLossX86CCEnv
import Proofs.QuicDetectLossFinalWords
import Proofs.QuicDetectLossTrailerData
import Proofs.QuicDetectLossX86SafeSweep
import Proofs.QuicDetectLossGeometry

namespace Quic.DetectLoss.Machine.X86_64


open X86
open Quic.Baseline
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event)
open Quic.Put24.Contract (Load Profile)
open Quic.DetectLoss.Registered

open Quic.HeapFree.Registered (inside)
open Quic.HeapAlloc.Registered (inside_offset offset_nat offset_in)
open Quic.StreamAdvance.X86_64 (MemoryFrame)
set_option maxRecDepth 30000
set_option maxHeartbeats 650000
set_option linter.unusedSimpArgs false

variable {os : OS} {a : Invocation os} {l : Load os.profile} {s t : Cpu} {p : Buffers}


open Quic.HeapFree.X86_64 (ambient)


variable {d : Children l} {off : Nat}

variable {z : Deployment l a}

open Quic.HeapFree.Registered (Access)
variable {i : Nat} {item : Expected.Slot} {rows : List HistoryEntry} {row : HistoryEntry}

variable {ack : Nat} {log : Option RecordGone.X86_64.History}

structure Within (a : Invocation os) (z : Deployment l a) (s : Cpu) (xs : History)
    (t : Cpu) (n : Nat) : Prop where
  walk : Walk a z s xs t
  limit : count xs ≤ n

namespace Within
variable {xs ys : History} {m n : Nat} {u : Cpu}

theorem cat (x : Within a z s xs t m) (y : Within a z t ys u n) :
    Within a z s (xs ++ ys) u (m+n) := by
  refine ⟨.join x.walk y.walk,?_⟩
  simpa only [count,List.map_append,List.sum_append] using Nat.add_le_add x.limit y.limit

theorem raise (x : Within a z s xs t m) (le : m ≤ n) : Within a z s xs t n :=
  ⟨x.walk,Nat.le_trans x.limit le⟩

theorem localBlock (z : Deployment l a) {es : List Event} (run : Steps (buffers a).entry es s t)
    (scope : Fits os.profile (buffers a) es n) : Within a z s [.block es] t n := by
  exact ⟨.block ⟨run,scope.safe⟩,by simpa only [count,List.map_cons,List.map_nil,List.sum_cons,
    List.sum_nil,Piece.count,Nat.add_zero] using scope.bound⟩

end Within

def retireBudget (p : Buffers) := 160 + 6 * (2240 + 2448 * p.extent)
def perSlot (p : Buffers) := 224 + retireBudget p

def slotLog (a : Invocation os) (ack i : Nat) (item : Expected.Slot) (log : Option RecordGone.X86_64.History) : History :=
  let p := buffers a
  [.block (recordSetup p (connection a)),.record (recordTrace a),.block (slotTrace a i item ack)] ++
    match log with
    | none => []
    | some xs => [.block (retireSetup p),.retire xs,.block (retireBack p)]

def allSlots (a : Invocation os) (ack i : Nat) : List (Option RecordGone.X86_64.History) → History
  | [] => []
  | x :: xs =>
    match a.input.x.occupied[i]? with
    | none => []
    | some item => slotLog a ack i item x ++ allSlots a ack (i+1) xs

theorem check_lookup (e : Loaded l a) {u : Cpu} (entry : RecordStart a s i)
    (run : RecordRun (z.calls.load .record) s (recordTrace a) u) :
    Within a z s [.record (recordTrace a)] u 16 := by
  refine ⟨.record (entry.toLaunched.location e) run,?_⟩
  simp only [count,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Piece.count,Nat.add_zero]
  cases os <;> exact (by decide : 10 ≤ 16)

theorem ScanRound.within (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    (round : ScanRound a z.retirement ack i s log t) :
    ∃ item, a.input.x.occupied[i]? = some item ∧
      Within a z s (slotLog a ack i item log) t (perSlot (buffers a) + 20 * rowsUsed a.input.x i) := by
  cases round with
  | keep atSlot kept lead entry lookup process =>
    have test := Within.localBlock z lead (check_recordSetup e)
    have read := check_lookup (z := z) e entry lookup
    have scan := Within.localBlock z process (check_slot e valid atSlot ack)
    exact ⟨_,atSlot,(test.cat (read.cat scan)).raise (by unfold perSlot;omega)⟩
  | @remove item u v w b c t xs atSlot lost lead entry lookup process setup child retirement back bound witness =>
    have test := Within.localBlock z lead (check_recordSetup e)
    have read := check_lookup (z := z) e entry lookup
    have scan := Within.localBlock z process (check_slot e valid atSlot ack)
    have stage := Within.localBlock z setup (check_retireSetup e)
    have call : Within a z b [.retire xs] c (retireBudget (buffers a)) := by
      refine ⟨.retire (child.toLaunched.location e) retirement,?_⟩
      simpa only [count,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Piece.count,Nat.add_zero] using bound
    have next := Within.localBlock z back (check_retireBack e)
    exact ⟨_,atSlot,((test.cat (read.cat scan)).cat (stage.cat (call.cat next))).raise (by unfold perSlot;omega)⟩

theorem ScanRounds.within (e : Loaded l a) (valid : a.input.x.space ≤ 2)
    {logs} (rounds : ScanRounds a z.retirement ack i s logs t) :
    Within a z s (allSlots a ack i logs) t
      (logs.length * perSlot (buffers a) + 20 * rowsLeft a.input.x i) := by
  induction rounds with
  | stop => exact ⟨.stop _,Nat.zero_le _⟩
  | @step i s u t log logs first rest ih =>
    obtain ⟨item,atSlot,fit⟩ := first.within (z := z) e valid
    have monotone := rows_left_le a.input.x atSlot
    rw [allSlots,atSlot,List.length_cons,Nat.add_mul,Nat.one_mul]
    exact (fit.cat ih).raise (by unfold rowsUsed;omega)

end Quic.DetectLoss.Machine.X86_64
