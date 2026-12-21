import Proofs.QuicOnAckRISCV64VisitBound

noncomputable section
namespace Quic.OnAck.RISCV64
open LeanRV64D LeanRV64D.Functions Sail.ConcurrencyInterfaceV1
open Quic.RISCV64.LinuxRAM
open Quic.HeapAlloc (Bytes)
open Quic.HeapFree.Registered (Event inside)
open Quic.HeapFree.RISCV64 (reg mappedRead mappedBytesView StoreGrant patch)
open Quic.Put24.Contract (Load)
open Quic.OnAck.Registered
open Quic.StreamFree.Registered (wordAt written submem subvalid)
open Quic.HeapAlloc.Registered (offset_nat)

set_option maxRecDepth 50000
set_option maxHeartbeats 22000000

variable {l : Load .linuxRV} {a : Invocation} {s : RAMMachine}

open Quic.RISCV64.WordRAM


open Quic.StreamFree.Registered (wordAt)
variable {q : Request} {k : SpaceID} {m : Bytes}

variable {u : Bytes} {z : Evidence} {n : Address}

open Quic.DetectLoss.Registered (Ring)

variable {ring : Ring} {count i : Nat} {row : Receipt} {rs : List Range}

variable {α : Type} {rows : List Receipt} {top : Address}

abbrev SentLog (α : Type) := List (Observation (Sum SpaceLog (Sum RecordLog (Sum RecordGone.RISCV64.History α))))

inductive SentTrace (α : Type) (a : Invocation) (q : Request) (rs : List Range)
    (ring : Ring) (rows : List Receipt) (initial : Bytes) (top : Address) :
    Nat → List Receipt → SentLog α → Prop where
  | stop {i} : SentTrace α a q rs ring rows initial top i []
      ((retireGuardLog a.b).map Observation.step)
  | step {i row todo u log es} (prior : Retiring a.b q rs ring rows initial i u)
      (idx : rows[i]? = some row)
      (call : Called RecordGone.RISCV64.History.count a.b q rs row log)
      (seen : SeenSent a ring i row u log)
      (tail : SentTrace α a q rs ring rows initial top (i+1) todo es) :
      SentTrace α a q rs ring rows initial top i (row::todo)
        (visitSentLog α a q rs ring i row top log ++ es)

theorem SentTrace.bound {todo es} (charge : α → Nat)
    (h : SentTrace α a q rs ring rows m top i todo es) :
    cost (sentCharge charge) es ≤ 4 + todo.length * visitLimit a.b rs := by
  induction h with
  | stop =>
    rw [costSteps,List.length_nil,Nat.zero_mul,Nat.add_zero]
    exact of_decide_eq_true rfl
  | @step i row todo u log es _ _ call _ _ ih =>
    rw [costAppend,List.length_cons,Nat.succ_mul]
    have := visitSentBound charge a q rs ring i row top call
    omega

theorem visitSentLog_eq {a' : Invocation} (eq : a.b = a'.b)
    (α : Type) (q : Request) (rs : List Range) (ring : Ring) (i : Nat)
    (row : Receipt) (top : Address) (log : Option RecordGone.RISCV64.History) :
    visitSentLog α a q rs ring i row top log = visitSentLog α a' q rs ring i row top log := by
  cases log <;> simp only [visitSentLog,retireSlotLog,recordRoute,removeLog,goneRoute,eq]

theorem SeenSent.equal {a' : Invocation} {w v : Bytes} {c d}
    (eq : a.b = a'.b) (same : SameCalls .linuxRV a.b q rs ring rows m u)
    (left : Retiring a.b q rs ring rows m i w) (right : Retiring a'.b q rs ring rows u i v)
    (idx : rows[i]? = some row)
    (one : Called RecordGone.RISCV64.History.count a.b q rs row c)
    (two : Called RecordGone.RISCV64.History.count a'.b q rs row d)
    (first : SeenSent a ring i row w c) (second : SeenSent a' ring i row v d) : c = d := by
  unfold Called at one two
  by_cases yes : row.newly q.space rs
  · rw [if_pos yes] at one two
    obtain ⟨l,rfl,_⟩ := one
    obtain ⟨j,rfl,_⟩ := two
    simp only [SeenSent] at first second
    rw [← eq] at second right
    exact congrArg some (first.equal second (same i row w v left right idx yes))
  rw [if_neg yes] at one two
  exact one.trans two.symm

theorem SentTrace.equal {a' : Invocation} {todo es fs}
    (eq : a.b = a'.b) (same : SameCalls .linuxRV a.b q rs ring rows m u)
    (left : SentTrace α a q rs ring rows m top i todo es)
    (right : SentTrace α a' q rs ring rows u top i todo fs) : es = fs := by
  induction left generalizing fs with
  | stop => cases right;rw [eq]
  | step prior idx call seen _ ih =>
    cases right with
    | step other _ call' seen' tail =>
      rw [SeenSent.equal eq same prior other idx call call' seen seen',
        visitSentLog_eq eq,ih tail]

end Quic.OnAck.RISCV64
